import Init

namespace Kneser3.KG83.Katona.Orbit

/-- Choose the first image, then recurse on the remaining labels. -/
private def enumerate {α : Type} [BEq α] : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n + 1, xs => xs.flatMap fun x => (enumerate n (xs.erase x)).map (x :: ·)

private theorem mem_enumerate {α : Type} [BEq α] [LawfulBEq α]
    {n : Nat} {xs ys : List α} (hlen : xs.length = n) :
    ys ∈ enumerate n xs ↔ ys.Perm xs := by
  induction n generalizing xs ys with
  | zero =>
    have hnil : xs = [] := List.length_eq_zero_iff.mp hlen
    subst xs
    simp [enumerate]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨x, hx, htail⟩ := List.mem_flatMap.mp h
      obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp htail
      have hlen' : (xs.erase x).length = n := by simp [List.length_erase_of_mem hx, hlen]
      exact ((ih hlen').mp ht |>.cons x).trans (List.perm_cons_erase hx).symm
    · intro h
      cases ys with
      | nil =>
        have := h.length_eq
        simp [hlen] at this
      | cons x tail =>
        have hx : x ∈ xs := h.mem_iff.mp (by simp)
        have hlen' : (xs.erase x).length = n := by simp [List.length_erase_of_mem hx, hlen]
        have ht := (h.trans (List.perm_cons_erase hx)).cons_inv
        exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨tail, (ih hlen').mpr ht, rfl⟩⟩

private theorem nodup_enumerate {α : Type} [BEq α] [LawfulBEq α]
    (n : Nat) {xs : List α} (h : xs.Nodup) : (enumerate n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [enumerate]
  | succ n ih =>
    rw [enumerate, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro x _
      rw [List.pairwise_map]
      exact (ih (h.erase x)).imp (fun hne heq => hne (List.cons.inj heq).2)
    · apply h.imp
      intro a b hab x hx y hy hxy
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      exact hab (List.cons.inj hxy).1

/-- A linear order is represented by its images at positions 0 through 7. -/
def orders : List (List (Fin 8)) :=
  enumerate 8 (List.finRange 8)

theorem mem_orders {xs : List (Fin 8)} :
    xs ∈ orders ↔ xs.Perm (List.finRange 8) :=
  mem_enumerate List.length_finRange

theorem orders_nodup : orders.Nodup :=
  nodup_enumerate 8 (List.nodup_finRange 8)

theorem orders_length_pos : 0 < orders.length := by
  have h : List.finRange 8 ∈ orders := mem_orders.mpr (.refl _)
  exact List.length_pos_iff.mpr (fun hnil => by simp [hnil] at h)

/-- An arbitrary relabeling, with both inverse laws explicit. -/
structure Relabeling where
  forward : Fin 8 → Fin 8
  backward : Fin 8 → Fin 8
  backward_forward : ∀ i, backward (forward i) = i
  forward_backward : ∀ i, forward (backward i) = i

private theorem map_finRange_perm (f g : Fin 8 → Fin 8)
    (hgf : ∀ i, g (f i) = i) (hfg : ∀ i, f (g i) = i) :
    ((List.finRange 8).map f).Perm (List.finRange 8) := by
  have hnd : ((List.finRange 8).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.nodup_finRange 8).imp (fun hne heq =>
      hne (by simpa only [hgf] using congrArg g heq))
  apply (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange 8)).mpr
  intro i
  exact ⟨fun _ => List.mem_finRange i,
    fun _ => List.mem_map.mpr ⟨g i, List.mem_finRange _, hfg i⟩⟩

/-- Left composition by a permutation preserves the multiset of all orders. -/
theorem orders_reindex (p : Relabeling) :
    (orders.map (List.map p.forward)).Perm orders := by
  have hf := map_finRange_perm p.forward p.backward p.backward_forward p.forward_backward
  have hg := map_finRange_perm p.backward p.forward p.forward_backward p.backward_forward
  have hinj : ∀ a b : List (Fin 8), a.map p.forward = b.map p.forward → a = b :=
    fun _ _ => (List.map_inj_right (fun x y h =>
      by simpa only [p.backward_forward] using congrArg p.backward h)).mp
  have hnd : (orders.map (List.map p.forward)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact orders_nodup.imp (fun hne heq => hne (hinj _ _ heq))
  apply (List.perm_ext_iff_of_nodup hnd orders_nodup).mpr
  intro xs
  constructor
  · intro h
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp h
    exact mem_orders.mpr (((mem_orders.mp hy).map p.forward).trans hf)
  · intro hx
    refine List.mem_map.mpr ⟨xs.map p.backward, ?_, ?_⟩
    · exact mem_orders.mpr (((mem_orders.mp hx).map p.backward).trans hg)
    · simp [List.map_map, Function.comp_def, p.forward_backward]

/-- Every natural-valued column sum is unchanged by relabeling the orders. -/
theorem sum_reindex (p : Relabeling) (w : List (Fin 8) → Nat) :
    (orders.map (fun xs => w (xs.map p.forward))).sum = (orders.map w).sum := by
  simpa only [List.map_map, Function.comp_def] using
    ((orders_reindex p).map w).sum_nat

/-- A relabeling witnessing pointwise column transport gives equal marginals. -/
theorem marginal_eq (p : Relabeling) (w w' : List (Fin 8) → Nat)
    (h : ∀ xs ∈ orders, w' xs = w (xs.map p.forward)) :
    (orders.map w').sum = (orders.map w).sum := by
  rw [List.map_congr_left h, sum_reindex p]

#print axioms mem_orders
#print axioms orders_nodup
#print axioms orders_length_pos
#print axioms orders_reindex
#print axioms sum_reindex
#print axioms marginal_eq

end Kneser3.KG83.Katona.Orbit
