import KG83

namespace Kneser3.KG83

noncomputable def inner8 (f g : Divisor (TripleV 8)) : Int :=
  tot (KG3 8).vs (fun x => f x * g x)

noncomputable def energy8 (D f : Divisor (TripleV 8)) : Int :=
  56 * inner8 f (lap (KG3 8) f) - 112 * inner8 D f +
    2 * deg (KG3 8) D * tot (KG3 8).vs f

private theorem inner8_add_left (f g h : Divisor (TripleV 8)) :
    inner8 (fun x => f x + g x) h = inner8 f h + inner8 g h := by
  simp only [inner8, Int.add_mul, tadd]

private theorem inner8_add_right (f g h : Divisor (TripleV 8)) :
    inner8 f (fun x => g x + h x) = inner8 f g + inner8 f h := by
  simp only [inner8, Int.mul_add, tadd]

private theorem lap_add8 (f g : Divisor (TripleV 8)) :
    lap (KG3 8) (fun x => f x + g x) =
      fun x => lap (KG3 8) f x + lap (KG3 8) g x := by
  funext x
  unfold lap
  rw [← tadd]
  apply teq
  intro y
  have h : f x + g x - (f y + g y) = (f x - f y) + (g x - g y) := by
    omega
  rw [h, Int.mul_add]

/-- Symmetry of the Laplacian with respect to the vertex sum. -/
theorem inner8_lap_symm (f g : Divisor (TripleV 8)) :
    inner8 f (lap (KG3 8) g) = inner8 g (lap (KG3 8) f) := by
  let G := KG3 8
  have diag :
      tot G.vs (fun x => tot G.vs (fun y => f x * (adj G x y * g x))) =
      tot G.vs (fun x => tot G.vs (fun y => g x * (adj G x y * f x))) := by
    exact teq fun x => teq fun y => by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have cross :
      tot G.vs (fun x => tot G.vs (fun y => f x * (adj G x y * g y))) =
      tot G.vs (fun x => tot G.vs (fun y => g x * (adj G x y * f y))) := by
    conv => lhs; rw [swap]
    exact teq fun x => teq fun y => by
      rw [adj_swap G y x]
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  change tot G.vs (fun x => f x * lap G g x) =
    tot G.vs (fun x => g x * lap G f x)
  simp only [lap, ← tscale, Int.mul_sub, tsub]
  rw [diag, cross]

/-- The energy increment for adding a firing vector. -/
theorem energy8_add (D f g : Divisor (TripleV 8)) :
    energy8 D (fun x => f x + g x) - energy8 D f =
      56 * inner8 g (lap (KG3 8) g) - 112 * inner8 (fire (KG3 8) D f) g +
        2 * deg (KG3 8) D * tot (KG3 8).vs g := by
  have hfire :
      inner8 (fire (KG3 8) D f) g =
        inner8 D g - inner8 g (lap (KG3 8) f) := by
    unfold fire inner8
    simp only [Int.sub_mul, tsub]
    exact congrArg (fun z => tot (KG3 8).vs (fun x => D x * g x) - z)
      (teq fun x => Int.mul_comm _ _)
  rw [hfire]
  simp only [energy8, lap_add8, inner8_add_left, inner8_add_right, tadd, Int.mul_add]
  rw [inner8_lap_symm f g]
  omega

/-- The indicator's Laplacian quadratic form counts its cut once. -/
theorem inner8_ones_lap (H : Side (TripleV 8)) :
    inner8 (ones H) (lap (KG3 8) (ones H)) = cut (KG3 8) H := by
  unfold inner8 cut
  change tot (KG3 8).vs (fun x => bit (H x) * lap (KG3 8) (ones H) x) = _
  rw [flux]
  exact teq fun x => teq fun y => by
    by_cases hx : H x <;> by_cases hy : H y <;> simp [ones, hx, hy]

/-- The energy increment for firing a subset once. -/
theorem energy8_add_ones (D f : Divisor (TripleV 8)) (H : Side (TripleV 8)) :
    energy8 D (fun x => f x + ones H x) - energy8 D f =
      56 * cut (KG3 8) H - 112 * inner8 (fire (KG3 8) D f) (ones H) +
        2 * deg (KG3 8) D * size (KG3 8) H := by
  have h := energy8_add D f (ones H)
  rw [inner8_ones_lap H] at h
  exact h

end Kneser3.KG83
