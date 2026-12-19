import KG83Excess
import KG83CanonicalPath

namespace Kneser3.KG83

open Katona

private theorem pathExcess_sum_perm {xs ys : List Int} (h : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [Int.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem pathExcess_reindex (p : Orbit.Relabeling) (f : TripleV 8 → Int) :
    tot T8 (fun x => f (relabelTriple p x)) = tot T8 f := by
  simpa only [tot, List.map_map, Function.comp_def] using
    pathExcess_sum_perm ((T8_reindex p).map f)

private theorem pathNeighbors_moveSide (p : Orbit.Relabeling) (C : Side (TripleV 8))
    (x : TripleV 8) :
    neighborsIn (moveSide p C) (relabelTriple p x) = neighborsIn C x := by
  unfold neighborsIn
  rw [vs_eq]
  rw [← pathExcess_reindex p
    (fun y => adj (KG3 8) (relabelTriple p x) y * bit (moveSide p C y))]
  apply teq
  intro y
  have hedge : (KG3 8).edge (relabelTriple p x) (relabelTriple p y) =
      (KG3 8).edge x y := disj3_relabelTriple p x y
  simp only [adj, hedge, moveSide_relabelTriple]

private theorem pathExcess_moveSide (p : Orbit.Relabeling) (C : Side (TripleV 8)) :
    outsideExcess (moveSide p C) = outsideExcess C := by
  unfold outsideExcess
  rw [vs_eq]
  rw [← pathExcess_reindex p
    (fun x => bit (outside (moveSide p C) x) * max 0 (neighborsIn (moveSide p C) x - 1))]
  apply teq
  intro x
  simp only [outside, moveSide_relabelTriple, pathNeighbors_moveSide]

private theorem pathExcess_moveFour (p : Orbit.Relabeling) (a b c d : TripleV 8) :
    moveSide p (fun x => x = a ∨ x = b ∨ x = c ∨ x = d) =
      (fun x => x = relabelTriple p a ∨ x = relabelTriple p b ∨
        x = relabelTriple p c ∨ x = relabelTriple p d) := by
  funext x
  apply propext
  have heq (r : TripleV 8) : relabelTriple p.inverse x = r ↔ x = relabelTriple p r := by
    constructor
    · intro h
      simpa only [relabelTriple_inverse_right] using congrArg (relabelTriple p) h
    · intro h
      simpa only [relabelTriple_inverse] using congrArg (relabelTriple p.inverse) h
  simp only [moveSide, heq]

private def pathExcessDec (C : Side (TripleV 8)) [DecidablePred C] : Int :=
  tot T8 fun x =>
    if C x then 0
    else max 0 (tot T8 (fun y => if C y then adj (KG3 8) x y else 0) - 1)

private theorem pathExcess_eq_dec (C : Side (TripleV 8)) [DecidablePred C] :
    outsideExcess C = pathExcessDec C := by
  unfold outsideExcess pathExcessDec
  rw [vs_eq]
  apply teq
  intro x
  by_cases hx : C x
  · have hn : ¬ outside C x := fun h => h hx
    simp [bit_n hn, hx]
  · have hn : outside C x := hx
    simp only [bit_y hn, Int.one_mul, if_neg hx]
    have hcount : neighborsIn C x =
        tot T8 (fun y => if C y then adj (KG3 8) x y else 0) := by
      unfold neighborsIn
      rw [vs_eq]
      apply teq
      intro y
      by_cases hy : C y <;> simp [hy]
    rw [hcount]

-- Each implication checks the nine neighbors of the canonical third vertex
-- other than the second vertex. In particular it includes any closing edge.
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem pathExcess_367 :
    ∀ d ∈ T8, disj3 (t8 3 6 7) d = true → d ≠ t8 0 1 2 →
      4 ≤ pathExcessDec (fun x => x = t8 3 4 5 ∨ x = t8 0 1 2 ∨ x = t8 3 6 7 ∨ x = d) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem pathExcess_346 :
    ∀ d ∈ T8, disj3 (t8 3 4 6) d = true → d ≠ t8 0 1 2 →
      4 ≤ pathExcessDec (fun x => x = t8 3 4 5 ∨ x = t8 0 1 2 ∨ x = t8 3 4 6 ∨ x = d) := by
  decide +kernel

/-- Four distinct vertices along a three-edge walk force at least four units of
excess outside their four-set, including when the endpoints are adjacent. -/
theorem outsideExcess_ge_four_of_path {a b c d : TripleV 8}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : (KG3 8).edge a b = true) (ebc : (KG3 8).edge b c = true)
    (ecd : (KG3 8).edge c d = true) :
    4 ≤ outsideExcess (fun x => x = a ∨ x = b ∨ x = c ∨ x = d) := by
  let U : Side (TripleV 8) := fun x => x = a ∨ x = b ∨ x = c
  have hroot : Root3 U a b c := by
    have eba := ((KG3 8).symm b a).trans eab
    refine ⟨hab, hac, hbc, ⟨Or.inl rfl, Or.inr (Or.inl rfl), eab⟩,
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), ebc⟩,
      common_neighbor_nonedge eba ebc, ?_⟩
    intro x hx hax hbx hcx
    rcases hx with h | h | h
    · exact (hax h.symm).elim
    · exact (hbx h.symm).elim
    · exact (hcx h.symm).elim
  obtain ⟨p, ha, hb, hc⟩ := root3_canonicalPath hroot
  have hd : relabelTriple p d ≠ t8 0 1 2 := by
    rw [← hb]
    intro h
    apply hbd
    simpa only [relabelTriple_inverse] using congrArg (relabelTriple p.inverse) h.symm
  have he : disj3 (relabelTriple p c) (relabelTriple p d) = true :=
    (disj3_relabelTriple p c d).trans ecd
  rw [← pathExcess_moveSide p, pathExcess_moveFour, ha, hb]
  rcases hc with hc | hc
  · rw [hc] at he ⊢
    rw [pathExcess_eq_dec]
    exact pathExcess_367 _ (T8_full _) he hd
  · rw [hc] at he ⊢
    rw [pathExcess_eq_dec]
    exact pathExcess_346 _ (T8_full _) he hd

#print axioms outsideExcess_ge_four_of_path

end Kneser3.KG83

namespace Kneser3.KG83

theorem zeroCount_ge_26_of_four_path (D : Divisor (TripleV 8))
    (hD : Effective D) (hR : RankOne (KG3 8) D) (hdeg : deg (KG3 8) D ≤ 34)
    (hsmall : ∀ F : Side (TripleV 8), 0 < size (KG3 8) F → size (KG3 8) F ≤ 4 →
      ¬ Effective (fire (KG3 8) D (ones F)))
    {a b c d : TripleV 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : (KG3 8).edge a b = true) (ebc : (KG3 8).edge b c = true)
    (ecd : (KG3 8).edge c d = true)
    (C : Side (TripleV 8)) (eqC : C = fun x => x = a ∨ x = b ∨ x = c ∨ x = d)
    (hC : Egg (KG3 8) C) (h4 : size (KG3 8) C = 4) (hz : ∀ x, C x → D x = 0) :
    26 ≤ zeroCount D := by
  have hlegal := ((zero_egg_size_le_four D C hD hR hdeg hsmall hC hz).2 h4).1
  have hupper := outsideExcess_le_zeroCount_sub_22 D C hD hdeg hlegal
  have hlower : 4 ≤ outsideExcess C := by
    rw [eqC]
    exact outsideExcess_ge_four_of_path hab hac had hbc hbd hcd eab ebc ecd
  omega

end Kneser3.KG83
