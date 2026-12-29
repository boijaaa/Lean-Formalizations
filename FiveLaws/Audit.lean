import Lean
import Compare
import Transport
import Capacity
import Order

/-!
# 証明の依存検査
実際の証明項に直接出現する定数を調べ、所定の定理への経路が切れたら失敗させる。
ファイル名やコメントの一致は根拠にしない。共通定理が唯一の証明方法という意味ではない。
-/
open Lean

private def hasEdge (env : Environment) (src dst : Name) : Bool :=
  match (env.find? src).bind ConstantInfo.value? with
  | some e => e.getUsedConstants.contains dst
  | none => false

private def chains : List (List Name) := [
  [``Compare.Exploration.stop_from_bits, ``Common.factor, ``Common.criterion],
  [``Compare.Exploration.minimum, ``Common.distinct_bound, ``Common.symbol_bound, ``Common.criterion],
  [``Compare.Circuit.external, ``Common.criterion],
  [``Compare.Circuit.internal, ``Common.collision, ``Common.clash, ``Common.criterion],
  [``Capacity.minimum_action, ``Common.symbol_bound, ``Common.criterion],
  [``Compare.Questions.exact_repair, ``Common.extra_iff, ``Common.factor, ``Common.criterion],
  [``Compare.Questions.adaptive_limit, ``Common.no_adaptive_rescue, ``Common.collision, ``Common.clash, ``Common.criterion],
  [``RelayBound.exact_minimum, ``RelayBound.compact5_recovers, ``Common.factor, ``Common.criterion],
  [``RelayBound.exact_minimum, ``RelayBound.adaptive_lower, ``Common.distinct_bound, ``Common.symbol_bound, ``Common.criterion],
  [``Compare.Learning.exact_repair, ``Common.extra_iff, ``Common.factor, ``Common.criterion],
  [``Compare.Learning.missing, ``Common.collision, ``Common.clash, ``Common.criterion],
  [``Transport.no_xor, ``Transport.monotone_table, ``Epistemic.monotone],
  [``Ordered.cannot_compute, ``Ordered.information_vs_order, ``Ordered.separator]
]

run_cmd do
  let env ← getEnv
  for path in chains do
    for (a,b) in path.zip path.tail do
      if !hasEdge env a b then
        throwError "missing proof dependency {a} -> {b}"
    logInfo m!"PASS {String.intercalate " -> " (path.map fun n => n.toString)}"

-- 独立した5研究と比較定理の公開名について、補足の有限検査にだけ
-- Lean.ofReduceBool を許す。証明されていない仮定の混入を防ぐ。
run_cmd do
  let env ← getEnv
  let roots := [`SIE,`NLSIE,`AionKairos,`Shanti,`Epistemic,`Common,
                `Compare,`RelayBound,`Transport,`Ordered,`Capacity]
  let mut total := 0
  let mut native := 0
  for (name, decl) in env.constants.toList do
    if roots.any (fun r => r.isPrefixOf name) && !name.isInternal then
      if let .thmInfo _ := decl then
        let used ← Lean.collectAxioms name
        for a in used do
          if ![`propext,`Classical.choice,`Quot.sound].contains a then
            unless (`Capacity).isPrefixOf name && a == `Lean.ofReduceBool do
              throwError "unexpected dependency {name} -> {a}"
        total := total + 1
        if used.contains `Lean.ofReduceBool then native := native + 1
  logInfo m!"Environment check passed. Theorem declarations incl. generated ones: {total}; with Lean.ofReduceBool: {native}."

#print axioms Common.criterion
#print axioms Common.pairwise_is_not_global
#print axioms Compare.Exploration.minimum
#print axioms Compare.Circuit.picking
#print axioms Compare.Questions.exact_repair
#print axioms RelayBound.exact_minimum
#print axioms Compare.Learning.exact_repair
#print axioms Ordered.separator
#print axioms Transport.no_xor
#print axioms Transport.intervention_boundary
#print axioms Capacity.minimum_action
