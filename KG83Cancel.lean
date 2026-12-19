import KG83Orbit
import KG83Average

namespace Kneser3.KG83.Katona.Average

private theorem cancel_arith (n ms mp s p f : Nat) (hn : 0 < n)
    (hs : 56 * ms = n * 32) (hp : 280 * mp = n * 320)
    (hsize : f = s + 2*p) (hbudget : s*ms+p*mp ≤ n*12) : f ≤ 21 := by
  rw [Nat.mul_comm n 32] at hs
  rw [Nat.mul_comm n 320] at hp
  have hms : 7 * ms = 4 * n := by omega
  have hmp : 7 * mp = 8 * n := by omega
  have hscaled : n * (4 * f) ≤ n * 84 := by
    calc
      n * (4 * f) =
          s * (4 * n) + p * (8 * n) := by
        rw [hsize, Nat.mul_add 4, Nat.mul_add n, ← Nat.mul_assoc 4 2]
        ac_rfl
      _ = 7 * (s * ms + p * mp) := by
        rw [← hms, ← hmp, Nat.mul_add]
        ac_rfl
      _ ≤ 7 * (n * 12) := Nat.mul_le_mul_left 7 hbudget
      _ = n * 84 := by
        rw [Nat.mul_left_comm 7 n 12]
  have hcancel : 4 * f ≤ 84 := by
    apply Nat.le_of_mul_le_mul_left
    · exact hscaled
    · exact hn
  omega

private theorem totalWeight_eq_sum_map {α : Type} (f : α → Nat) (xs : List α) :
    totalWeight f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [totalWeight, ih]

/-- The order orbit yields the size bound from the row counts and the
fixed-cycle cap. Each column's relabeling transports its weights to those
of a reference column of the same kind. -/
theorem almostIntersecting_size_le_21_of_orders {A B V : Type}
    (allSingles : List A) (allPairs : List B)
    (singles : List A) (pairs : List B) (family : List V)
    (ws : List (Fin 8) → A → Nat) (wp : List (Fin 8) → B → Nat)
    (selected : List (Fin 8) → List Object)
    (singleRef : A) (pairRef : B)
    (hallSingles : allSingles.length = 56) (hallPairs : allPairs.length = 280)
    (hsMem : ∀ a ∈ singles, a ∈ allSingles)
    (hpMem : ∀ b ∈ pairs, b ∈ allPairs)
    (hsize : family.length = singles.length + 2 * pairs.length)
    (hsRow : ∀ c ∈ Orbit.orders, totalWeight (ws c) allSingles = 32)
    (hpRow : ∀ c ∈ Orbit.orders, totalWeight (wp c) allPairs = 320)
    (hsReindex : ∀ a ∈ allSingles, ∃ p : Orbit.Relabeling,
      ∀ c ∈ Orbit.orders, ws c a = ws (c.map p.forward) singleRef)
    (hpReindex : ∀ b ∈ allPairs, ∃ p : Orbit.Relabeling,
      ∀ c ∈ Orbit.orders, wp c b = wp (c.map p.forward) pairRef)
    (hsub : ∀ c ∈ Orbit.orders, (selected c).Sublist objects)
    (hcompat : ∀ c ∈ Orbit.orders,
      (selected c).Pairwise (fun x y => compatible x y = true))
    (haccount : ∀ c ∈ Orbit.orders,
      totalWeight (ws c) singles + totalWeight (wp c) pairs =
        totalWeight weight (selected c)) :
    family.length ≤ 21 := by
  let n := Orbit.orders.length
  let ms := totalWeight (fun c => ws c singleRef) Orbit.orders
  let mp := totalWeight (fun c => wp c pairRef) Orbit.orders
  have hsUniform : ∀ a ∈ allSingles,
      totalWeight (fun c => ws c a) Orbit.orders = ms := by
    intro a ha
    obtain ⟨p, hp⟩ := hsReindex a ha
    simpa only [ms, totalWeight_eq_sum_map] using
      Orbit.marginal_eq p (fun c => ws c singleRef) (fun c => ws c a) hp
  have hpUniform : ∀ b ∈ allPairs,
      totalWeight (fun c => wp c b) Orbit.orders = mp := by
    intro b hb
    obtain ⟨p, hp⟩ := hpReindex b hb
    simpa only [mp, totalWeight_eq_sum_map] using
      Orbit.marginal_eq p (fun c => wp c pairRef) (fun c => wp c b) hp
  have hs := uniform_marginal Orbit.orders allSingles ws 32 ms hsRow hsUniform
  have hp := uniform_marginal Orbit.orders allPairs wp 320 mp hpRow hpUniform
  rw [hallSingles] at hs
  rw [hallPairs] at hp
  have hbudget := family_weight_le Orbit.orders singles pairs ws wp ms mp 12
    (fun a ha => hsUniform a (hsMem a ha))
    (fun b hb => hpUniform b (hpMem b hb))
    (fun c hc => by
      rw [haccount c hc]
      exact fixedCycle_bound (hsub c hc) (hcompat c hc))
  exact cancel_arith n ms mp singles.length pairs.length family.length Orbit.orders_length_pos hs hp hsize hbudget

#print axioms almostIntersecting_size_le_21_of_orders

end Kneser3.KG83.Katona.Average
