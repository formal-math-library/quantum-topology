import Canon.Topology.Knot.FiniteType.JacobiDiagram.TransportKit

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

universe u₂

/-- One step of the extension: after `σ`, a swap sends `σ s` to `φ s`. -/
def extendStep (φ : ℕ → ℕ) (σ : Equiv.Perm ℕ) (s : ℕ) : Equiv.Perm ℕ :=
  Equiv.swap (σ s) (φ s) * σ

/-- A permutation of `ℕ` agreeing with `φ` on `F` when `φ` is injective there: one swap for each
position of `F`, in increasing order. -/
def extendPerm (F : Finset ℕ) (φ : ℕ → ℕ) : Equiv.Perm ℕ :=
  (F.sort).foldl (extendStep φ) 1

/-- The swaps along a list of fresh positions keep the positions already sent to `φ` (those
satisfying `P`) and send the new ones to `φ`. -/
theorem foldl_extendStep_apply (φ : ℕ → ℕ) : ∀ (l : List ℕ) (σ : Equiv.Perm ℕ) (P : ℕ → Prop),
    l.Nodup → (∀ s ∈ l, ¬ P s) →
    (∀ s t, (P s ∨ s ∈ l) → (P t ∨ t ∈ l) → φ s = φ t → s = t) →
    (∀ s, P s → σ s = φ s) → ∀ s, (P s ∨ s ∈ l) → l.foldl (extendStep φ) σ s = φ s
  | [], σ, P, _, _, _, hσ, s, hs => hs.elim (hσ s) fun h => by cases h
  | a :: l, σ, P, hnd, hP, hinj, hσ, s, hs => by
    obtain ⟨hal, hnd⟩ := List.nodup_cons.1 hnd
    have hPa : ¬ P a := hP a (List.mem_cons.2 (Or.inl rfl))
    have conv : ∀ s, ((P s ∨ s = a) ∨ s ∈ l) ↔ (P s ∨ s ∈ a :: l) := by
      intro s
      rw [List.mem_cons]
      tauto
    refine foldl_extendStep_apply φ l (extendStep φ σ a) (fun s => P s ∨ s = a) hnd
      (fun s hs h => h.elim (hP s (List.mem_cons_of_mem a hs)) fun e => hal (e ▸ hs))
      (fun s t hs ht => hinj s t ((conv s).1 hs) ((conv t).1 ht)) ?_ s ((conv s).2 hs)
    rintro s (hs | rfl)
    · have hsa : s ≠ a := fun e => hPa (e ▸ hs)
      rw [extendStep, Equiv.Perm.mul_apply, hσ s hs]
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rw [← hσ s hs]
        exact fun e => hsa (σ.injective e)
      · exact fun e => hsa (hinj s a (Or.inl hs) (Or.inr (List.mem_cons.2 (Or.inl rfl))) e)
    · rw [extendStep, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- `extendPerm F φ` agrees with `φ` on `F` when `φ` is injective on `F`. -/
theorem extendPerm_apply {F : Finset ℕ} {φ : ℕ → ℕ} (hφ : Set.InjOn φ F) {s : ℕ} (hs : s ∈ F) :
    extendPerm F φ s = φ s :=
  foldl_extendStep_apply φ _ 1 (fun _ => False) (Finset.sort_nodup F _) (fun _ _ h => h)
    (fun _ _ hs ht h => hφ (Finset.mem_coe.2 ((Finset.mem_sort (s := F) _).1 (hs.resolve_left id)))
      (Finset.mem_coe.2 ((Finset.mem_sort (s := F) _).1 (ht.resolve_left id))) h)
    (fun _ h => h.elim) s (Or.inr ((Finset.mem_sort (s := F) _).2 hs))

variable {X : TangleSkeleton} {Y : Type u₂}

/-- `D` with its feet moved by the permutation `ψ` of positions (by `footPerm ψ`); vertices and
legs stay. -/
def relabelFeet (ψ : Equiv.Perm ℕ) (D : JacobiDiagram X Y) : JacobiDiagram X Y where
  ends := D.ends.map (footPerm ψ).toEmbedding
  pair e := footPerm ψ (D.pair ((footPerm ψ).symm e))
  pair_pair e := by simp only [Equiv.symm_apply_apply, D.pair_pair, Equiv.apply_symm_apply]
  pair_eq_self e := by
    rw [Finset.mem_map_equiv, ← D.pair_eq_self, ← Equiv.eq_symm_apply]
  inner_mem v k k' h := by
    rw [Finset.mem_map_equiv] at h ⊢
    exact D.inner_mem v k k' h

/-- Moving the feet of `D` by a permutation `ψ` of positions that keeps the order of the feet
along each arc and their cyclic order along each circle gives an isomorphic diagram. -/
theorem isIso_relabelFeet (ψ : Equiv.Perm ℕ) (D : JacobiDiagram X Y)
    (harc : ∀ a s t, .foot (.inr a) s ∈ D.ends → .foot (.inr a) t ∈ D.ends → s < t → ψ s < ψ t)
    (hcyc : ∀ j s t u, .foot j s ∈ D.ends → .foot j t ∈ D.ends → .foot j u ∈ D.ends → s < t →
      t < u → ψ s < ψ t ∧ ψ t < ψ u ∨ ψ t < ψ u ∧ ψ u < ψ s ∨ ψ u < ψ s ∧ ψ s < ψ t) :
    IsIso D (relabelFeet ψ D) :=
  ⟨footPerm ψ, fun e => by
      show footPerm ψ (D.pair ((footPerm ψ).symm (footPerm ψ e))) = _
      rw [Equiv.symm_apply_apply],
    fun v => ⟨v, 0, fun k => by rw [add_zero]; rfl⟩, fun _ n => ⟨n, rfl⟩, fun _ => ψ,
    fun _ _ => rfl, harc, hcyc⟩

/-- The extension of a finite, injective, arc-monotone map `φ` of the positions of the feet of
`D`, keeping their cyclic order on circles, moves `D` to an isomorphic diagram. -/
theorem isIso_relabelFeet_extendPerm (D : JacobiDiagram X Y) {F : Finset ℕ} {φ : ℕ → ℕ}
    (hφ : Set.InjOn φ F) (hF : ∀ j t, HalfEdge.foot j t ∈ D.ends → t ∈ F)
    (harc : ∀ a s t, .foot (.inr a) s ∈ D.ends → .foot (.inr a) t ∈ D.ends → s < t → φ s < φ t)
    (hcyc : ∀ j s t u, .foot j s ∈ D.ends → .foot j t ∈ D.ends → .foot j u ∈ D.ends → s < t →
      t < u → φ s < φ t ∧ φ t < φ u ∨ φ t < φ u ∧ φ u < φ s ∨ φ u < φ s ∧ φ s < φ t) :
    IsIso D (relabelFeet (extendPerm F φ) D) := by
  refine isIso_relabelFeet _ D (fun a s t hs ht hst => ?_) fun j s t u hs ht hu hst htu => ?_
  · rw [extendPerm_apply hφ (hF _ _ hs), extendPerm_apply hφ (hF _ _ ht)]
    exact harc a s t hs ht hst
  · rw [extendPerm_apply hφ (hF _ _ hs), extendPerm_apply hφ (hF _ _ ht),
      extendPerm_apply hφ (hF _ _ hu)]
    exact hcyc j s t u hs ht hu hst htu

end JacobiDiagram
