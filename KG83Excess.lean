import KG83ZeroCut

namespace Kneser3.KG83

/-- Number of vertices carrying zero chips. -/
noncomputable def zeroCount (D : Divisor (TripleV 8)) : Int :=
  size (KG3 8) (fun x => D x = 0)

/-- Total number of chips beyond the first chip at each occupied vertex. -/
def excess (D : Divisor (TripleV 8)) : Int :=
  tot (KG3 8).vs (fun x => max 0 (D x - 1))

/-- Number of neighbors of a vertex in the shore `C`. -/
noncomputable def neighborsIn (C : Side (TripleV 8)) (x : TripleV 8) : Int :=
  tot (KG3 8).vs (fun y => adj (KG3 8) x y * bit (C y))

/-- Chips beyond the first that outside vertices must spend to fire the complement. -/
noncomputable def outsideExcess (C : Side (TripleV 8)) : Int :=
  tot (KG3 8).vs (fun x => bit (outside C x) * max 0 (neighborsIn C x - 1))

theorem excess_eq_degree_add_zeroCount_sub_56
    (D : Divisor (TripleV 8)) (hD : Effective D) :
    excess D = deg (KG3 8) D + zeroCount D - 56 := by
  have hpoint (x : TripleV 8) :
      max 0 (D x - 1) = D x - bit (outside (fun y => D y = 0) x) := by
    have hxnn : 0 ≤ D x := hD x
    change max 0 (D x - 1) = D x - bit (D x ≠ 0)
    by_cases hx : D x = 0
    · simp [hx]
      omega
    · rw [bit_y hx]
      omega
  have hsum : excess D =
      deg (KG3 8) D - size (KG3 8) (outside (fun y => D y = 0)) := by
    unfold excess deg size
    rw [← tsub]
    exact teq hpoint
  have htotal := size_total (fun x => D x = 0)
  change zeroCount D + size (KG3 8) (outside (fun y => D y = 0)) = 56 at htotal
  omega

theorem zeroCount_ge_22 (D : Divisor (TripleV 8))
    (hD : Effective D) (hdeg : deg (KG3 8) D ≤ 34) :
    22 ≤ zeroCount D := by
  have hn : 0 ≤ excess D := tpos (fun _ => by omega)
  have he := excess_eq_degree_add_zeroCount_sub_56 D hD
  omega

/-- On the firing shore the Laplacian charges exactly the neighbors in `C`. -/
theorem neighborsIn_le_of_legal_outside (D : Divisor (TripleV 8))
    (C : Side (TripleV 8))
    (hlegal : Effective (fire (KG3 8) D (ones (outside C))))
    (x : TripleV 8) (hx : outside C x) :
    neighborsIn C x ≤ D x := by
  have hlap : lap (KG3 8) (ones (outside C)) x = neighborsIn C x := by
    unfold lap neighborsIn
    apply teq
    intro y
    by_cases hy : C y
    · have hny : ¬ outside C y := fun h => h hy
      simp only [ones, bit_y hx, bit_n hny, bit_y hy, Int.sub_zero]
    · have hout : outside C y := hy
      simp only [ones, bit_y hx, bit_y hout, bit_n hy, Int.sub_self, Int.mul_zero]
  have h := hlegal x
  change 0 ≤ D x - lap (KG3 8) (ones (outside C)) x at h
  rw [hlap] at h
  omega

theorem outsideExcess_le_zeroCount_sub_22 (D : Divisor (TripleV 8))
    (C : Side (TripleV 8)) (hD : Effective D) (hdeg : deg (KG3 8) D ≤ 34)
    (hlegal : Effective (fire (KG3 8) D (ones (outside C)))) :
    outsideExcess C ≤ zeroCount D - 22 := by
  have hle : outsideExcess C ≤ excess D := by
    unfold outsideExcess excess
    apply tle
    intro x
    by_cases hx : outside C x
    · have h := neighborsIn_le_of_legal_outside D C hlegal x hx
      simp only [bit_y hx, Int.one_mul]
      omega
    · simp only [bit_n hx, Int.zero_mul]
      omega
  have he := excess_eq_degree_add_zeroCount_sub_56 D hD
  omega

theorem chip_le_one_of_zeroCount_eq_22 (D : Divisor (TripleV 8))
    (hD : Effective D) (hdeg : deg (KG3 8) D ≤ 34)
    (hz : zeroCount D = 22) (x : TripleV 8) :
    D x ≤ 1 := by
  have he := excess_eq_degree_add_zeroCount_sub_56 D hD
  have hnonpos : excess D ≤ 0 := by omega
  by_cases h : D x ≤ 1
  · exact h
  · have hpos : 0 < excess D := by
      have hlt : tot (KG3 8).vs (fun _ => 0) < tot (KG3 8).vs (fun y => max 0 (D y - 1)) := by
        apply tlt
        · intro y _
          omega
        · exact ⟨x, (KG3 8).full x, by omega⟩
      rw [tzero] at hlt
      exact hlt
    omega

end Kneser3.KG83
