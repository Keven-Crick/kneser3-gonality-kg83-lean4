import KG83Zero
import KG83Cut

namespace Kneser3.KG83

private theorem legal_cut_le_degree (D : Divisor (TripleV 8)) (F : Side (TripleV 8))
    (hD : Effective D) (hlegal : Effective (fire (KG3 8) D (ones F))) :
    cut (KG3 8) F ≤ deg (KG3 8) D := by
  rw [← inner8_ones_lap]
  unfold inner8 deg
  apply tle
  intro x
  by_cases hx : F x
  · have h := hlegal x
    change 0 ≤ D x - lap (KG3 8) (ones F) x at h
    simp only [ones, bit_y hx, Int.one_mul]
    omega
  · simpa only [ones, bit_n hx, Int.zero_mul] using hD x

private theorem small_shore_of_cut_le_34 (A : Side (TripleV 8))
    (hcut : cut (KG3 8) A ≤ 34) :
    size (KG3 8) A ≤ 4 ∨ size (KG3 8) (outside A) ≤ 4 := by
  have htotal := size_total A
  by_cases ha : size (KG3 8) A ≤ 4
  · exact Or.inl ha
  by_cases hb : size (KG3 8) (outside A) ≤ 4
  · exact Or.inr hb
  exfalso
  have noFive (B : Side (TripleV 8)) (hB : cut (KG3 8) B ≤ 34)
      (hfive : size (KG3 8) B = 5) : False := by
    have hmantel := fiveMantel B hfive
    have hregular := cut_plus_twoE (n := 8) (by decide) B
    rw [show choose3 (8 - 3) = 10 by decide, hfive] at hregular
    omega
  have hcutOut : cut (KG3 8) (outside A) ≤ 34 := by
    rwa [cut_out]
  have hneA : size (KG3 8) A ≠ 5 := fun h => noFive A hcut h
  have hneB : size (KG3 8) (outside A) ≠ 5 := fun h => noFive (outside A) hcutOut h
  have hmono := shore_mono 6 (size (KG3 8) A) (by omega) (by omega)
  have hspec := spectral8 A
  omega

/-- A legal firing can leave a shore of at most four vertices containing the zero egg. -/
theorem exists_small_complement_of_zero_egg
    (D : Divisor (TripleV 8)) (C : Side (TripleV 8))
    (hD : Effective D) (hR : RankOne (KG3 8) D) (hdeg : deg (KG3 8) D ≤ 34)
    (hsmall : ∀ F : Side (TripleV 8), 0 < size (KG3 8) F → size (KG3 8) F ≤ 4 →
      ¬ Effective (fire (KG3 8) D (ones F)))
    (hC : Egg (KG3 8) C) (hzero : ∀ x, C x → D x = 0) :
    ∃ F : Side (TripleV 8), inside C (outside F) ∧
      Effective (fire (KG3 8) D (ones F)) ∧
      size (KG3 8) (outside F) ≤ 4 ∧ cut (KG3 8) F ≤ deg (KG3 8) D := by
  obtain ⟨F, ⟨x, hx⟩, hsub, hlegal⟩ :=
    exists_legal_firing_disjoint_zero_egg D C hD hR hC hzero
  have hpos : 0 < size (KG3 8) F := by
    unfold size
    rw [← tzero (KG3 8).vs]
    apply tlt
    · intro y _
      rcases b01 (F y) with hy | hy <;> omega
    · exact ⟨x, (KG3 8).full x, by rw [bit_y hx]; decide⟩
  have hcut := legal_cut_le_degree D F hD hlegal
  have hout : size (KG3 8) (outside F) ≤ 4 :=
    (small_shore_of_cut_le_34 F (Int.le_trans hcut hdeg)).resolve_left
      (fun h => hsmall F hpos h hlegal)
  exact ⟨F, hsub, hlegal, hout, hcut⟩

/-- A zero egg has at most four vertices. At equality its complement fires legally
and the cut of the egg is bounded by the degree of the divisor. -/
theorem zero_egg_size_le_four
    (D : Divisor (TripleV 8)) (C : Side (TripleV 8))
    (hD : Effective D) (hR : RankOne (KG3 8) D) (hdeg : deg (KG3 8) D ≤ 34)
    (hsmall : ∀ F : Side (TripleV 8), 0 < size (KG3 8) F → size (KG3 8) F ≤ 4 →
      ¬ Effective (fire (KG3 8) D (ones F)))
    (hC : Egg (KG3 8) C) (hzero : ∀ x, C x → D x = 0) :
    size (KG3 8) C ≤ 4 ∧
      (size (KG3 8) C = 4 →
        Effective (fire (KG3 8) D (ones (outside C))) ∧
        cut (KG3 8) C ≤ deg (KG3 8) D) := by
  obtain ⟨F, hsub, hlegal, hout, hcut⟩ :=
    exists_small_complement_of_zero_egg D C hD hR hdeg hsmall hC hzero
  have hsize := size_mono hsub
  refine ⟨Int.le_trans hsize hout, ?_⟩
  intro hfour
  have heq : size (KG3 8) C = size (KG3 8) (outside F) := by omega
  have hCeq : outside F = C :=
    funext (fun x => propext (side_eq_of_sub_eq_size (KG3 8) hsub heq x))
  constructor
  · have hFeq : outside C = F := by
      rw [← hCeq]
      exact funext (fun x => propext ⟨fun h => Classical.byContradiction h,
        fun h hn => hn h⟩)
    rwa [hFeq]
  · rw [← hCeq, cut_out]
    exact hcut

end Kneser3.KG83
