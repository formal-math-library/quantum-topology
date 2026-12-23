import Canon.Topology.Knot.FiniteType.JacobiDiagram.GlueRelabel
import Canon.Topology.Knot.FiniteType.JacobiDiagram.FootExtend


noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

universe u₁ u₂ u₃ u₄

section Perms

variable {X : TangleSkeleton} {Y : Type u₂}

def vlPerm (β : Equiv.Perm ℕ) (ρ : ℕ → Fin 3) (μ : Equiv.Perm ℕ) :
    Equiv.Perm (HalfEdge X Y) where
  toFun
    | .inner v k => .inner (β v) (k + ρ v)
    | .leg y n => .leg y (μ n)
    | .foot j t => .foot j t
  invFun
    | .inner w k => .inner (β.symm w) (k - ρ (β.symm w))
    | .leg y n => .leg y (μ.symm n)
    | .foot j t => .foot j t
  left_inv
    | .inner v k => by
      show HalfEdge.inner (β.symm (β v)) (k + ρ v - ρ (β.symm (β v))) = .inner v k
      rw [Equiv.symm_apply_apply, add_sub_cancel_right]
    | .leg y n => by
      show HalfEdge.leg y (μ.symm (μ n)) = .leg y n
      rw [Equiv.symm_apply_apply]
    | .foot .. => rfl
  right_inv
    | .inner w k => by
      show HalfEdge.inner (β (β.symm w)) (k - ρ (β.symm w) + ρ (β.symm w)) = .inner w k
      rw [Equiv.apply_symm_apply, sub_add_cancel]
    | .leg y n => by
      show HalfEdge.leg y (μ (μ.symm n)) = .leg y n
      rw [Equiv.apply_symm_apply]
    | .foot .. => rfl

theorem vlPerm_inner (β : Equiv.Perm ℕ) (ρ : ℕ → Fin 3) (μ : Equiv.Perm ℕ) (v : ℕ) (k : Fin 3) :
    vlPerm (X := X) (Y := Y) β ρ μ (.inner v k) = .inner (β v) (k + ρ v) :=
  rfl

theorem vlPerm_leg (β : Equiv.Perm ℕ) (ρ : ℕ → Fin 3) (μ : Equiv.Perm ℕ) (y : Y) (n : ℕ) :
    vlPerm (X := X) (Y := Y) β ρ μ (.leg y n) = .leg y (μ n) :=
  rfl

theorem vlPerm_symm_keeps (β : Equiv.Perm ℕ) (ρ : ℕ → Fin 3) (μ : Equiv.Perm ℕ) (v : ℕ) :
    ∃ w r, ∀ k, (vlPerm (X := X) (Y := Y) β ρ μ).symm (.inner v k) = .inner w (k + r) :=
  ⟨β.symm v, -ρ (β.symm v), fun k => by
    show HalfEdge.inner (β.symm v) (k - ρ (β.symm v)) = _
    rw [sub_eq_add_neg]⟩

theorem vlPerm_keeps (β : Equiv.Perm ℕ) (ρ : ℕ → Fin 3) (μ : Equiv.Perm ℕ) (v : ℕ) :
    ∃ w r, ∀ k, (vlPerm (X := X) (Y := Y) β ρ μ).symm.symm (.inner v k) = .inner w (k + r) :=
  ⟨β v, ρ v, fun _ => rfl⟩

def relabelBy (τ : Equiv.Perm (HalfEdge X Y)) (F : JacobiDiagram X Y)
    (hτ : ∀ v, ∃ w r, ∀ k, τ.symm (.inner v k) = .inner w (k + r)) : JacobiDiagram X Y where
  ends := F.ends.map τ.toEmbedding
  pair e := τ (F.pair (τ.symm e))
  pair_pair e := by simp only [Equiv.symm_apply_apply, F.pair_pair, Equiv.apply_symm_apply]
  pair_eq_self e := by
    rw [Finset.mem_map_equiv, ← F.pair_eq_self, ← Equiv.eq_symm_apply]
  inner_mem v k k' h := by
    obtain ⟨w, r, hw⟩ := hτ v
    rw [Finset.mem_map_equiv, hw] at h ⊢
    exact F.inner_mem w _ _ h

theorem isRelabel_relabelBy (τ : Equiv.Perm (HalfEdge X Y)) (F : JacobiDiagram X Y)
    (hτ : ∀ v, ∃ w r, ∀ k, τ.symm (.inner v k) = .inner w (k + r)) :
    IsRelabel τ F (relabelBy τ F hτ) := fun e => by
  show τ (F.pair (τ.symm (τ e))) = _
  rw [Equiv.symm_apply_apply]

theorem isIso_relabelBy_vlPerm (β μ : Equiv.Perm ℕ) (ρ : ℕ → Fin 3) (F : JacobiDiagram X Y) :
    IsIso F (relabelBy (vlPerm β ρ μ) F (vlPerm_symm_keeps β ρ μ)) :=
  ⟨vlPerm β ρ μ, isRelabel_relabelBy _ _ _, fun v => ⟨β v, ρ v, fun _ => rfl⟩,
    fun _ n => ⟨μ n, rfl⟩, fun _ t => t, fun _ _ => rfl, fun _ _ _ _ _ h => h,
    fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩

theorem _root_.JacobiWheels.lt_bound_of_leg_mem {D : JacobiDiagram X Y} {y : Y} {n : ℕ}
    (h : .leg y n ∈ D.ends) : n < D.indexBound := by
  unfold indexBound
  refine lt_of_lt_of_le ?_ (Finset.le_sup h)
  exact Nat.lt_succ_self n

end Perms

section Matchings

def legMap (μ : Equiv.Perm ℕ) : Equiv.Perm (ℕ × ℕ) where
  toFun p := (μ p.1, p.2)
  invFun p := (μ.symm p.1, p.2)
  left_inv p := by simp only [Equiv.symm_apply_apply]
  right_inv p := by simp only [Equiv.apply_symm_apply]

theorem map_legMap_symm (μ : Equiv.Perm ℕ) (M : Finset (ℕ × ℕ)) :
    (M.map (legMap μ).toEmbedding).map (legMap μ.symm).toEmbedding = M := by
  ext p
  rw [Finset.mem_map_equiv, Finset.mem_map_equiv]
  show (μ.symm (μ.symm.symm p.1), p.2) ∈ M ↔ p ∈ M
  rw [Equiv.symm_symm, Equiv.symm_apply_apply]

theorem injOn_fst_map_legMap (μ : Equiv.Perm ℕ) {M : Finset (ℕ × ℕ)}
    (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ))) :
    Set.InjOn Prod.fst (↑(M.map (legMap μ).toEmbedding) : Set (ℕ × ℕ)) := by
  intro a ha b hb e
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
  rw [h₁ ha' hb' (μ.injective e)]

theorem injOn_snd_map_legMap (μ : Equiv.Perm ℕ) {M : Finset (ℕ × ℕ)}
    (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ))) :
    Set.InjOn Prod.snd (↑(M.map (legMap μ).toEmbedding) : Set (ℕ × ℕ)) := by
  intro a ha b hb e
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
  rw [h₂ ha' hb' e]

theorem sum_map_symm_apply {α : Type u₃} {β : Type u₄} (σ : Equiv.Perm α) (a : α ⊕ β) :
    Sum.map σ id (Sum.map σ.symm id a) = a := by
  rcases a with a | a
  · exact congrArg Sum.inl (σ.apply_symm_apply a)
  · rfl

end Matchings

section Open

theorem sum_sub_mem_of_bij {R : Type u₁} [CommRing R] {V : Type u₂} [AddCommGroup V] [Module R V]
    {P : Submodule R V} {ι : Type u₃} {S S' : Finset ι} {f f' : ι → V} (i j : ι → ι)
    (hi : ∀ a ∈ S, i a ∈ S') (hj : ∀ a ∈ S', j a ∈ S) (hl : ∀ a ∈ S, j (i a) = a)
    (hr : ∀ a ∈ S', i (j a) = a) (h : ∀ a ∈ S, f a - f' (i a) ∈ P) :
    ∑ a ∈ S, f a - ∑ a ∈ S', f' a ∈ P := by
  rw [← Finset.sum_nbij' (f := fun a => f' (i a)) (g := f') i j hi hj hl hr fun _ _ => rfl,
    ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ h

variable (R : Type u₁) [CommRing R]

end Open

end JacobiDiagram
