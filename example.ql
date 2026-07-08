/**
 * @kind problem
 * @problem.severity warning
 * @id cpp/ffmpeg-packet-size-mul-overflow-candidate
 */

import cpp
import semmle.code.cpp.dataflow.new.DataFlow
import semmle.code.cpp.dataflow.new.TaintTracking

/**
 * 1. 匹配 FFmpeg 风格 decode 函数：
 *
 *   xxx(AVCodecContext *avctx,
 *       AVFrame *frame,
 *       int *got_frame,
 *       AVPacket *pkt)
 */
class DecodeFrameFunction extends Function {
  DecodeFrameFunction() {
    this.getNumberOfParameters() = 4 and
    this.getParameter(0).getType().toString().matches("%AVCodecContext%*%") and
    this.getParameter(1).getType().toString().matches("%AVFrame%*%") and
    this.getParameter(2).getType().toString().matches("%int%*%") and
    this.getParameter(3).getType().toString().matches("%AVPacket%*%")
  }

  Parameter getPacketParam() {
    result = this.getParameter(3)
  }
}

/**
 * 2. 匹配 pkt->size / avpkt->size。
 */
class PacketSizeAccess extends FieldAccess {
  PacketSizeAccess() {
    this.getTarget().getName() = "size" and
    exists(DecodeFrameFunction f, VariableAccess q |
      this.getEnclosingFunction() = f and
      q = this.getQualifier().getUnconverted() and
      q.getTarget() = f.getPacketParam()
    )
  }
}

/**
 * 3. 乘法必须出现在赋值右值中。
 */
predicate mulInAssignmentRhs(Assignment assign, MulExpr mul) {
  assign.getRValue() = mul
  or
  assign.getRValue().getAChild*() = mul
}

/**
 * 4. 粗略判断表达式是否是 32 位整型。
 */
predicate isInt32LikeExpr(Expr e) {
  e.getActualType().getSize() = 4 and
  e.getActualType().toString().matches("%int%") and
  not e.getActualType().toString().matches("%64%") and
  not e.getActualType().toString().matches("%long%") and
  not e.getActualType().toString().matches("%size_t%")
}

/**
 * 5. 从表达式里提取变量访问。
 */
predicate exprContainsVariableAccess(Expr e, VariableAccess va) {
  va = e
  or
  va = e.getAChild*()
}

/**
 * 6. 两个表达式是否访问同一个变量。
 */
predicate sameVariableAccess(Expr a, Expr b) {
  exists(VariableAccess va, VariableAccess vb |
    exprContainsVariableAccess(a, va) and
    exprContainsVariableAccess(b, vb) and
    va.getTarget() = vb.getTarget()
  )
}

/**
 * 7. 判断某个表达式对应的变量是否被前置 if 检查过。
 *
 * 策略：
 *   如果在同一函数中，某个 if 出现在该表达式之前，
 *   且 if 条件中出现了同一个变量，
 *   且 if 条件中有关系比较，
 *   则认为该变量被 guard 保护。
 */
predicate exprIsGuardedByIf(Expr e) {
  exists(IfStmt ifs, RelationalOperation rel |
    ifs.getEnclosingFunction() = e.getEnclosingFunction() and
    ifs.getLocation().getStartLine() < e.getLocation().getStartLine() and

    rel = ifs.getCondition().getAChild*() and
    sameVariableAccess(ifs.getCondition(), e)
  )
}

/**
 * 8. source: pkt->size
 *    sink: 乘法操作数
 *
 * 关键点：
 *   isBarrier 把被 if 检查过的变量当成 sanitizer。
 *
 * 这样：
 *
 *   nframes = pkt->size / avctx->block_align;
 *   if (nframes <= 0 || nframes > INT_MAX / avctx->frame_size)
 *       return AVERROR_INVALIDDATA;
 *   aaa = nframes;
 *   frame->nb_samples = avctx->frame_size * aaa;
 *
 * 在 nframes 处被 barrier 截断，
 * 后续 aaa 不再被认为是未保护 taint。
 */
module PacketSizeToMulConfig implements DataFlow::ConfigSig {
  predicate isSource(DataFlow::Node source) {
    exists(PacketSizeAccess p |
      source.asExpr() = p
    )
  }

  predicate isSink(DataFlow::Node sink) {
    exists(MulExpr mul |
      sink.asExpr() = mul.getAnOperand()
    )
  }

  predicate isBarrier(DataFlow::Node node) {
    exists(Expr e |
      node.asExpr() = e and
      exprIsGuardedByIf(e)
    )
  }
}

module PacketSizeToMulFlow = TaintTracking::Global<PacketSizeToMulConfig>;

/**
 * 9. 取乘法中的污染操作数。
 */
predicate taintedMulOperand(MulExpr mul, Expr taintedOperand) {
  exists(DataFlow::Node source, DataFlow::Node sink |
    PacketSizeToMulFlow::flow(source, sink) and
    sink.asExpr() = taintedOperand and
    taintedOperand = mul.getAnOperand()
  )
}

/**
 * 10. 最终查询。
 */
from DecodeFrameFunction f,
     Assignment assign,
     MulExpr mul,
     Expr taintedOperand
where
  assign.getEnclosingFunction() = f and
  mulInAssignmentRhs(assign, mul) and
  taintedMulOperand(mul, taintedOperand) and
  isInt32LikeExpr(mul) and
  isInt32LikeExpr(assign.getLValue())
select assign,
  "packet-size-derived value '" + taintedOperand.toString() +
  "' reaches 32-bit multiplication in assignment RHS without prior if guard. " +
  "mul='" + mul.toString() +
  "', assign='" + assign.toString() + "'"