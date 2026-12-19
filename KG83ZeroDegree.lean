import KG83Excess
import KG83ClawGeometry
import KG83DeleteBound

namespace Kneser3.KG83

private theorem chips_eq_boundary_of_legal_outside
    (D : Divisor (TripleV 8)) (C : Side (TripleV 8)) (hD : Effective D)
    (hdeg : deg (KG3 8) D ≤ 34) (hcut : cut (KG3 8) C = 34)
    (hlegal : Effective (fire (KG3 8) D (ones (outside C))))
    (x : TripleV 8) :
    D x = ones (outside C) x * lap (KG3 8) (ones (outside C)) x := by
  let charge : Divisor (TripleV 8) :=
    fun y => ones (outside C) y * lap (KG3 8) (ones (outside C)) y
  have hle (y : TripleV 8) : charge y ≤ D y := by
    by_cases hy : outside C y
    · have h := hlegal y
      change 0 ≤ D y - lap (KG3 8) (ones (outside C)) y at h
      simp only [charge, ones, bit_y hy, Int.one_mul]
      omega
    · simpa only [charge, ones, bit_n hy, Int.zero_mul] using hD y
  have hsum : tot (KG3 8).vs charge = 34 := by
    change inner8 (ones (outside C)) (lap (KG3 8) (ones (outside C))) = 34
    rw [inner8_ones_lap, cut_out, hcut]
  change D x = charge x
  apply Classical.byContradiction
  intro hne
  have hx := hle x
  have hlt : tot (KG3 8).vs charge < deg (KG3 8) D := by
    unfold deg
    exact tlt (fun y _ => hle y) ⟨x, (KG3 8).full x, by omega⟩
  omega

/-- With no small legal firing, the zero vertices induce maximum degree two
and number at most twenty-three. -/
theorem zero_degree_and_count
    (D : Divisor (TripleV 8)) (hD : Effective D) (hR : RankOne (KG3 8) D)
    (hdeg : deg (KG3 8) D ≤ 34)
    (hsmall : ∀ F : Side (TripleV 8), 0 < size (KG3 8) F → size (KG3 8) F ≤ 4 →
      ¬ Effective (fire (KG3 8) D (ones F))) :
    MaxDegreeTwo (fun x => D x = 0) ∧ zeroCount D ≤ 23 := by
  classical
  have small (C : Side (TripleV 8)) (hC : Egg (KG3 8) C)
      (hz : inside C (fun x => D x = 0)) :
      size (KG3 8) C ≤ 4 :=
    (zero_egg_size_le_four D C hD hR hdeg hsmall hC hz).1
  have hmax : MaxDegreeTwo (fun x => D x = 0) := by
    intro a b c d hab hac had hbc hbd hcd
    obtain ⟨ha, hb, eab⟩ := hab
    obtain ⟨_, hc, eac⟩ := hac
    obtain ⟨_, hd, ead⟩ := had
    have ne_of_edge {v w : TripleV 8} (h : (KG3 8).edge v w = true) : v ≠ w := by
      intro heq
      subst w
      rw [(KG3 8).loop v] at h
      cases h
    let C : Side (TripleV 8) := fun y => y = a ∨ y = b ∨ y = c ∨ y = d
    have htree : treeFour C :=
      claw_four (ne_of_edge eab) (ne_of_edge eac) (ne_of_edge ead)
        hbc hbd hcd eab eac ead
        (common_neighbor_nonedge eab eac) (common_neighbor_nonedge eab ead)
        (common_neighbor_nonedge eac ead)
    have hzero : inside C (fun x => D x = 0) := by
      intro y hy
      change y = a ∨ y = b ∨ y = c ∨ y = d at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    have hlegal :=
      ((zero_egg_size_le_four D C hD hR hdeg hsmall htree.1 hzero).2 htree.2.1).1
    have hpaid := chips_eq_boundary_of_legal_outside D C hD hdeg (treeFour_cut htree) hlegal
    obtain ⟨E, hE, hfive, hmeet, _⟩ :=
      claw_common_nonneighbors_egg eab eac ead hbc hbd hcd
    have hzE : inside E (fun x => D x = 0) := by
      intro x hx
      obtain ⟨na, nb, nc, nd⟩ := hmeet x hx
      by_cases hxC : C x
      · exact hzero x hxC
      have hlap : lap (KG3 8) (ones (outside C)) x = 0 := by
        unfold lap
        rw [← tzero (KG3 8).vs]
        apply teq
        intro y
        by_cases hy : C y
        · change y = a ∨ y = b ∨ y = c ∨ y = d at hy
          rcases hy with rfl | rfl | rfl | rfl
          · simp [adj, na]
          · simp [adj, nb]
          · simp [adj, nc]
          · simp [adj, nd]
        · simp only [ones, bit_y (show outside C x from hxC),
            bit_y (show outside C y from hy), Int.sub_self, Int.mul_zero]
      rw [hpaid x, hlap, Int.mul_zero]
    have hbound := small E hE hzE
    rw [hfive] at hbound
    omega
  exact ⟨hmax, size_le_23_of_maxDegreeTwo (fun x => D x = 0) hmax small⟩

end Kneser3.KG83
