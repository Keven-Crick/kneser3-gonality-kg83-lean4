import KG83Action
import KG83Roots

namespace Kneser3.KG83

open Katona

/-- Transport a side by pulling membership back along the inverse relabeling. -/
def moveSide (p : Orbit.Relabeling) (U : Side (TripleV 8)) : Side (TripleV 8) :=
  fun x => U (relabelTriple p.inverse x)

@[simp] theorem moveSide_relabelTriple (p : Orbit.Relabeling) (U : Side (TripleV 8))
    (x : TripleV 8) : moveSide p U (relabelTriple p x) ↔ U x := by
  simp only [moveSide, relabelTriple_inverse]

@[simp] theorem moveSide_inverse (p : Orbit.Relabeling) (U : Side (TripleV 8)) :
    moveSide p.inverse (moveSide p U) = U := by
  funext x
  change U (relabelTriple p.inverse (relabelTriple p x)) = U x
  rw [relabelTriple_inverse]

private theorem perm_sum_int {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [Int.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp] theorem size_moveSide (p : Orbit.Relabeling) (U : Side (TripleV 8)) :
    size (KG3 8) (moveSide p U) = size (KG3 8) U := by
  have h := (T8_reindex p.inverse).map (fun x => bit (U x))
  simpa only [size, vs_eq, tot, moveSide, List.map_map, Function.comp_def] using perm_sum_int h

private theorem relabel_ne_iff (p : Orbit.Relabeling) (a b : TripleV 8) :
    relabelTriple p a ≠ relabelTriple p b ↔ a ≠ b :=
  ⟨fun h e => h (congrArg (relabelTriple p) e), fun h e => h (by
    simpa only [relabelTriple_inverse] using congrArg (relabelTriple p.inverse) e)⟩

private theorem relabel_edge (p : Orbit.Relabeling) (a b : TripleV 8) :
    (KG3 8).edge (relabelTriple p a) (relabelTriple p b) = (KG3 8).edge a b :=
  disj3_relabelTriple p a b

@[simp] theorem sideNeighbor_moveSide_iff (p : Orbit.Relabeling) (U : Side (TripleV 8))
    (a b : TripleV 8) :
    sideNeighbor (moveSide p U) (relabelTriple p a) (relabelTriple p b) ↔
      sideNeighbor U a b := by
  simp only [sideNeighbor, moveSide_relabelTriple, relabel_edge]

private theorem relabel_ne_preimage (p : Orbit.Relabeling) {a x : TripleV 8}
    (h : relabelTriple p a ≠ x) : a ≠ relabelTriple p.inverse x :=
  fun e => h ((congrArg (relabelTriple p) e).trans (relabelTriple_inverse_right p x))

private theorem root3_moveSide (p : Orbit.Relabeling) {U : Side (TripleV 8)}
    {a b c : TripleV 8} (h : Root3 U a b c) :
    Root3 (moveSide p U) (relabelTriple p a) (relabelTriple p b) (relabelTriple p c) := by
  rcases h with ⟨hab, hac, hbc, eab, ebc, nac, isolated⟩
  unfold Root3
  simp only [relabel_ne_iff, sideNeighbor_moveSide_iff, relabel_edge]
  refine ⟨hab, hac, hbc, eab, ebc, nac, ?_⟩
  intro x hx hax hbx hcx
  have h := isolated (relabelTriple p.inverse x) hx
    (relabel_ne_preimage p hax) (relabel_ne_preimage p hbx) (relabel_ne_preimage p hcx)
  rw [← relabelTriple_inverse_right p x]
  simpa only [relabel_edge] using h

@[simp] theorem root3_moveSide_iff (p : Orbit.Relabeling) (U : Side (TripleV 8))
    (a b c : TripleV 8) :
    Root3 (moveSide p U) (relabelTriple p a) (relabelTriple p b) (relabelTriple p c) ↔
      Root3 U a b c := by
  refine ⟨?_, root3_moveSide p⟩
  intro h
  simpa only [moveSide_inverse, relabelTriple_inverse] using root3_moveSide p.inverse h

private theorem root4_moveSide (p : Orbit.Relabeling) {U : Side (TripleV 8)}
    {a b c d : TripleV 8} (h : Root4 U a b c d) :
    Root4 (moveSide p U) (relabelTriple p a) (relabelTriple p b) (relabelTriple p c)
      (relabelTriple p d) := by
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd, eab, ebc, ead, ecd, nac, nbd, isolated⟩
  unfold Root4
  simp only [relabel_ne_iff, sideNeighbor_moveSide_iff, relabel_edge]
  refine ⟨hab, hac, had, hbc, hbd, hcd, eab, ebc, ead, ecd, nac, nbd, ?_⟩
  intro x hx hax hbx hcx hdx
  have h := isolated (relabelTriple p.inverse x) hx
    (relabel_ne_preimage p hax) (relabel_ne_preimage p hbx)
    (relabel_ne_preimage p hcx) (relabel_ne_preimage p hdx)
  rw [← relabelTriple_inverse_right p x]
  simpa only [relabel_edge] using h

@[simp] theorem root4_moveSide_iff (p : Orbit.Relabeling) (U : Side (TripleV 8))
    (a b c d : TripleV 8) :
    Root4 (moveSide p U) (relabelTriple p a) (relabelTriple p b) (relabelTriple p c)
      (relabelTriple p d) ↔ Root4 U a b c d := by
  refine ⟨?_, root4_moveSide p⟩
  intro h
  simpa only [moveSide_inverse, relabelTriple_inverse] using root4_moveSide p.inverse h

/-- Every vertex has at most two neighbors in the induced graph on the side. -/
def MaxDegreeTwo (U : Side (TripleV 8)) : Prop :=
  ∀ ⦃a b c d : TripleV 8⦄,
    sideNeighbor U a b → sideNeighbor U a c → sideNeighbor U a d →
    b ≠ c → b ≠ d → c ≠ d → False

theorem maxDegreeTwo_of_treeFour_free {U : Side (TripleV 8)}
    (hfree : ∀ C, treeFour C → inside C U → False) : MaxDegreeTwo U := by
  intro a b c d hab hac had hbc hbd hcd
  exact no_three_side_neighbors hfree hab hac had hbc hbd hcd

private theorem maxDegreeTwo_moveSide (p : Orbit.Relabeling) {U : Side (TripleV 8)}
    (h : MaxDegreeTwo U) : MaxDegreeTwo (moveSide p U) := by
  intro a b c d hab hac had hbc hbd hcd
  have neighbor (x y : TripleV 8) (hxy : sideNeighbor (moveSide p U) x y) :
      sideNeighbor U (relabelTriple p.inverse x) (relabelTriple p.inverse y) :=
    (sideNeighbor_moveSide_iff p U _ _).mp (by
      simpa only [relabelTriple_inverse_right] using hxy)
  exact h (neighbor a b hab) (neighbor a c hac) (neighbor a d had)
    ((relabel_ne_iff p.inverse b c).mpr hbc) ((relabel_ne_iff p.inverse b d).mpr hbd)
    ((relabel_ne_iff p.inverse c d).mpr hcd)

@[simp] theorem maxDegreeTwo_moveSide_iff (p : Orbit.Relabeling) (U : Side (TripleV 8)) :
    MaxDegreeTwo (moveSide p U) ↔ MaxDegreeTwo U := by
  refine ⟨?_, maxDegreeTwo_moveSide p⟩
  intro h
  simpa only [moveSide_inverse] using maxDegreeTwo_moveSide p.inverse h

end Kneser3.KG83
