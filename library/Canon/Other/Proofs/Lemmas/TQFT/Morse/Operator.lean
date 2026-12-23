import Canon.Other.Proofs.Lemmas.Manifold.RegularBox
import Canon.Other.Proofs.Lemmas.TQFT.Morse.ElementaryOperator
import Canon.Other.Proofs.Lemmas.TQFT.Morse.SlabBoundary
import Canon.Other.Proofs.TQFT.Morse.Operator

/-!
# The operator of a Morse function does not depend on the subdivision

Two subdivisions for one function have their `i`-th numbers in one interval without critical
values, over which the components of the levels and of the slab agree. Identifying the components
of the levels this way carries the slab operators of the one subdivision to those of the other.

## Main results

* `labelledTensor.mapHomeomorph_injective`: transport is injective;
* `IsMorseOperator.unique`: a function on a bordism has at most one operator.
-/

noncomputable section

open Set Function
open scoped TensorProduct Manifold ContDiff

namespace Canon.TQFT

universe u v w

variable {k : Type u} [CommRing k] {A : Type*} [AddCommGroup A] [Module k A]

section Components

/-- Transport of labelled tensors along a homeomorphism is injective. -/
theorem labelledTensor.mapHomeomorph_injective {A : Type*} [AddCommGroup A] [Module k A]
    {M : Type v} [TopologicalSpace M] [Finite (ConnectedComponents M)] {N : Type w}
    [TopologicalSpace N] [Finite (ConnectedComponents N)] (d : M ≃ₜ N) :
    Function.Injective (labelledTensor.mapHomeomorph (k := k) (A := A) d) := fun a b h => by
  let φ := Classical.arbitrary (Labelling M)
  have := congrArg (fun c : labelledTensor k A N => c.1 (Labelling.push d φ)) h
  simp only [labelledTensor.mapHomeomorph_apply_push] at this
  exact labelledTensor.ext_of_apply φ ((TensorPower.cast k A _).injective this)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A labelling followed by a bijection of components. -/
def Labelling.mapComponents (e : ConnectedComponents M ≃ ConnectedComponents N) (φ : Labelling M) :
    Labelling N :=
  (finCongr (Nat.card_congr e).symm).trans (Equiv.trans φ e)

/-- The labelling which a bijection of components carries to the given one. -/
def Labelling.comapComponents (e : ConnectedComponents M ≃ ConnectedComponents N)
    (ψ : Labelling N) : Labelling M :=
  (finCongr (Nat.card_congr e)).trans (Equiv.trans ψ e.symm)

theorem Labelling.comap_mapComponents (e : ConnectedComponents M ≃ ConnectedComponents N)
    (φ : Labelling M) : Labelling.comapComponents e (Labelling.mapComponents e φ) = φ :=
  Equiv.ext fun i => by simp [Labelling.comapComponents, Labelling.mapComponents]

variable [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]

/-- Transport of labelled tensors along a bijection of components. -/
def labelledTensor.mapComponents (e : ConnectedComponents M ≃ ConnectedComponents N) :
    labelledTensor k A M →ₗ[k] labelledTensor k A N where
  toFun a := ⟨fun ψ => TensorPower.cast k A (Nat.card_congr e)
      (a.1 (Labelling.comapComponents e ψ)), fun ψ χ => by
    dsimp only
    rw [labelledTensor.apply_eq_reindex a (Labelling.comapComponents e ψ)
      (Labelling.comapComponents e χ)]
    unfold TensorPower.cast
    refine (PiTensorProduct.reindex_reindex
      ((Labelling.comapComponents e ψ).change (Labelling.comapComponents e χ))
      (finCongr (Nat.card_congr e)) (a.1 (Labelling.comapComponents e ψ))).trans
      (Eq.trans ?_ (PiTensorProduct.reindex_reindex (finCongr (Nat.card_congr e))
        (ψ.change χ) (a.1 (Labelling.comapComponents e ψ))).symm)
    refine congrArg (fun p => PiTensorProduct.reindex k (fun _ => A) p
      (a.1 (Labelling.comapComponents e ψ))) ?_
    exact Equiv.ext fun i => by simp [Labelling.comapComponents]⟩
  map_add' a b := Subtype.ext (funext fun ψ => map_add _ _ _)
  map_smul' c a := Subtype.ext (funext fun ψ =>
    map_smul (TensorPower.cast k A (Nat.card_congr e)) c (a.1 (Labelling.comapComponents e ψ)))

theorem labelledTensor.mapComponents_apply (e : ConnectedComponents M ≃ ConnectedComponents N)
    (a : labelledTensor k A M) (φ : Labelling M) :
    (labelledTensor.mapComponents e a).1 (Labelling.mapComponents e φ) =
      TensorPower.cast k A (Nat.card_congr e) (a.1 φ) := by
  change TensorPower.cast k A _ (a.1 _) = _
  rw [Labelling.comap_mapComponents]

theorem labelledTensor.mapComponents_mapHomeomorph {X : Type*} [TopologicalSpace X]
    [Finite (ConnectedComponents X)] (d : X ≃ₜ M) (d' : X ≃ₜ N)
    (e : ConnectedComponents M ≃ ConnectedComponents N)
    (he : ∀ x, e (ConnectedComponents.mk (d x)) = ConnectedComponents.mk (d' x))
    (a : labelledTensor k A X) :
    labelledTensor.mapComponents e (labelledTensor.mapHomeomorph d a) =
      labelledTensor.mapHomeomorph d' a := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (Labelling X))
  have hp : Labelling.mapComponents e (Labelling.push d φ) = Labelling.push d' φ :=
    Equiv.ext fun i => by
      obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe
        (φ (Fin.cast (Labelling.componentCount_eq d').symm i))
      simp only [Labelling.mapComponents, Labelling.push, Equiv.trans_apply, finCongr_apply]
      rw [show Fin.cast (Labelling.componentCount_eq d).symm
        (Fin.cast (Nat.card_congr e).symm i) =
          Fin.cast (Labelling.componentCount_eq d').symm i from rfl, ← hx]
      exact he x
  refine labelledTensor.ext_of_apply (Labelling.push d' φ) ?_
  rw [labelledTensor.mapHomeomorph_apply_push, ← hp, labelledTensor.mapComponents_apply,
    labelledTensor.mapHomeomorph_apply_push, TensorPower.cast_cast]

end Components

section Pieces

variable (C : CommFrobeniusAlgebra k) {M N S M' N' S' : Type v} [TopologicalSpace M]
  [TopologicalSpace N] [TopologicalSpace S] [TopologicalSpace M'] [TopologicalSpace N']
  [TopologicalSpace S'] [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]
  [Finite (ConnectedComponents M')] [Finite (ConnectedComponents N')]
  {i : M → S} {j : N → S} {hi : Continuous i} {hj : Continuous j}
  {i' : M' → S'} {j' : N' → S'} {hi' : Continuous i'} {hj' : Continuous j'}
  (eM : ConnectedComponents M ≃ ConnectedComponents M')
  (eN : ConnectedComponents N ≃ ConnectedComponents N')
  (eS : ConnectedComponents S ≃ ConnectedComponents S')
  (hM : ∀ c, eS (hi.connectedComponentsMap c) = hi'.connectedComponentsMap (eM c))
  (hN : ∀ c, eS (hj.connectedComponentsMap c) = hj'.connectedComponentsMap (eN c))

include hM hN

theorem ActsByPiece.transport {r p q : ℕ} {op : ⨂[k]^p C.obj.X →ₗ[k] ⨂[k]^q C.obj.X}
    {U : labelledTensor k C.obj.X M →ₗ[k] labelledTensor k C.obj.X N}
    (h : ActsByPiece C hi hj r p q op U) :
    ∃ U', ActsByPiece C hi' hj' r p q op U' ∧
      ∀ a, labelledTensor.mapComponents eN (U a) = U' (labelledTensor.mapComponents eM a) := by
  obtain ⟨hS, hcM, hcN, φ, ψ, σ, hφ, hψ, hU⟩ := h
  have eMc : componentCount M' = r + p := (Nat.card_congr eM).symm.trans hcM
  have eNc : componentCount N' = r + q := (Nat.card_congr eN).symm.trans hcN
  refine ⟨(labelledTensor.evalEquiv (Labelling.mapComponents eN ψ)).symm.toLinearMap ∘ₗ
      (TensorPower.cast k C.obj.X eNc.symm).toLinearMap ∘ₗ TensorPower.mulEquiv.toLinearMap ∘ₗ
        LinearMap.lTensor (⨂[k]^r C.obj.X) op ∘ₗ TensorPower.mulEquiv.symm.toLinearMap ∘ₗ
          (TensorPower.cast k C.obj.X eMc).toLinearMap ∘ₗ
            (labelledTensor.evalEquiv (Labelling.mapComponents eM φ)).toLinearMap,
    ⟨(Nat.card_congr eS).symm.trans hS, eMc, eNc, Labelling.mapComponents eM φ,
      Labelling.mapComponents eN ψ, Labelling.mapComponents eS σ, fun x => ?_, fun y => ?_,
      fun a => (labelledTensor.evalEquiv _).apply_symm_apply _⟩, fun a => ?_⟩
  · simp only [Labelling.mapComponents, Equiv.trans_apply, finCongr_apply, ← hM,
      Equiv.symm_trans_apply, Equiv.symm_apply_apply, finCongr_symm, Fin.val_cast]
    simpa using hφ (Fin.cast (Nat.card_congr eM).symm x)
  · simp only [Labelling.mapComponents, Equiv.trans_apply, finCongr_apply, ← hN,
      Equiv.symm_trans_apply, Equiv.symm_apply_apply, finCongr_symm, Fin.val_cast]
    simpa using hψ (Fin.cast (Nat.card_congr eN).symm y)
  · refine labelledTensor.ext_of_apply (Labelling.mapComponents eN ψ) (Eq.trans ?_
      ((labelledTensor.evalEquiv _).apply_symm_apply _).symm)
    simp only [labelledTensor.mapComponents_apply, hU a, LinearMap.comp_apply, LinearEquiv.coe_coe,
      labelledTensor.evalEquiv_apply, TensorPower.cast_cast]

theorem IsPieceOperator.transport
    {U : labelledTensor k C.obj.X M →ₗ[k] labelledTensor k C.obj.X N}
    (h : IsPieceOperator C hi hj U)
    {U' : labelledTensor k C.obj.X M' →ₗ[k] labelledTensor k C.obj.X N'}
    (h' : IsPieceOperator C hi' hj' U') (a : labelledTensor k C.obj.X M) :
    labelledTensor.mapComponents eN (U a) = U' (labelledTensor.mapComponents eM a) := by
  suffices ∃ U'', IsPieceOperator C hi' hj' U'' ∧
      ∀ a, labelledTensor.mapComponents eN (U a) = U'' (labelledTensor.mapComponents eM a) by
    obtain ⟨U'', h'', he⟩ := this
    rw [he, IsPieceOperator.unique C h'' h']
  obtain ⟨r, h | h | h | h | h⟩ := h <;>
    obtain ⟨U'', hU'', he⟩ := ActsByPiece.transport C eM eN eS hM hN h <;>
    refine ⟨U'', ⟨r, ?_⟩, he⟩
  · exact Or.inl hU''
  · exact Or.inr (Or.inl hU'')
  · exact Or.inr (Or.inr (Or.inl hU''))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hU'')))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hU'')))

end Pieces

section Subdivisions

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}

/-- Exactly `i` critical points lie below the `i`-th number of a subdivision, unless there are
none at all. -/
theorem ncard_critical_below {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht : IsMorseSubdivision (collarModel 1) f t) {x₀ : W.carrier}
    (hx₀ : IsCriticalPoint (collarModel 1) f x₀) (i : Fin (m + 1)) :
    {x | IsCriticalPoint (collarModel 1) f x ∧ f x < t i}.Finite ∧
      {x | IsCriticalPoint (collarModel 1) f x ∧ f x < t i}.ncard = i := by
  induction i using Fin.induction with
  | zero =>
    have : {x | IsCriticalPoint (collarModel 1) f x ∧ f x < t 0} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx =>
        hx.2.not_ge (ht.first.trans_le (ht.mem_Icc x hx.1).1)
    simp [this]
  | succ i ih =>
    obtain ⟨z, ⟨hz, hzI⟩, huniq⟩ :=
      ht.separates.resolve_left (fun h => h.2 x₀ hx₀) i
    have : {x | IsCriticalPoint (collarModel 1) f x ∧ f x < t i.succ} =
        insert z {x | IsCriticalPoint (collarModel 1) f x ∧ f x < t i.castSucc} := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases lt_or_ge (f x) (t i.castSucc) with h | h
        · exact Or.inr ⟨hx.1, h⟩
        · exact Or.inl (huniq x ⟨hx.1, lt_of_le_of_ne h fun e => ht.regular _ x hx.1 e.symm, hx.2⟩)
      · rcases hx with rfl | hx
        · exact ⟨hz, hzI.2⟩
        · exact ⟨hx.1, hx.2.trans (ht.strictMono i.castSucc_lt_succ)⟩
    rw [this, ncard_insert_of_notMem (fun h => hzI.1.not_gt h.2) ih.1, ih.2]
    exact ⟨ih.1.insert z, by simp⟩

/-- Two subdivisions have the same length. -/
theorem subdivision_length_eq {m m' : ℕ} {t : Fin (m + 1) → ℝ} {t' : Fin (m' + 1) → ℝ}
    (ht : IsMorseSubdivision (collarModel 1) f t)
    (ht' : IsMorseSubdivision (collarModel 1) f t') : m = m' := by
  by_cases h : ∃ x, IsCriticalPoint (collarModel 1) f x
  · obtain ⟨x₀, hx₀⟩ := h
    have key : ∀ {n : ℕ} {s : Fin (n + 1) → ℝ}, IsMorseSubdivision (collarModel 1) f s →
        {x | IsCriticalPoint (collarModel 1) f x}.ncard = n := fun {n s} hs => by
      have := (ncard_critical_below hs hx₀ (Fin.last n)).2
      rw [Fin.val_last] at this
      refine Eq.trans (congrArg ncard ?_) this
      ext x
      exact ⟨fun hx => ⟨hx, lt_of_le_of_ne (hs.last.symm ▸ (hs.mem_Icc x hx).2)
        (hs.regular _ x hx)⟩, And.left⟩
    exact (key ht).symm.trans (key ht')
  · push Not at h
    have key : ∀ {n : ℕ} {s : Fin (n + 1) → ℝ}, IsMorseSubdivision (collarModel 1) f s → n = 1 :=
      fun {n s} hs => by
        rcases hs.separates with ⟨h1, -⟩ | hsep
        · exact h1
        · rcases n.eq_zero_or_pos with rfl | hn
          · exact absurd (hs.first.symm.trans hs.last) zero_ne_one
          · obtain ⟨x, ⟨hx, -⟩, -⟩ := hsep ⟨0, hn⟩
            exact absurd hx (h x)
    exact (key ht).trans (key ht').symm

/-- No critical value lies between the numbers of two subdivisions at the same place. -/
theorem regular_between {m : ℕ} {t t' : Fin (m + 1) → ℝ}
    (ht : IsMorseSubdivision (collarModel 1) f t)
    (ht' : IsMorseSubdivision (collarModel 1) f t') (i : Fin (m + 1)) {x : W.carrier}
    (hx : IsCriticalPoint (collarModel 1) f x) :
    f x ∉ Icc (min (t i) (t' i)) (max (t i) (t' i)) := by
  intro hxI
  wlog hle : t i ≤ t' i generalizing t t'
  · exact this ht' ht (by rwa [min_comm, max_comm]) (le_of_not_ge hle)
  rw [min_eq_left hle, max_eq_right hle] at hxI
  obtain ⟨hfin, hn⟩ := ncard_critical_below ht hx i
  obtain ⟨hfin', hn'⟩ := ncard_critical_below ht' hx i
  have hsub : {y | IsCriticalPoint (collarModel 1) f y ∧ f y < t i} ⊂
      {y | IsCriticalPoint (collarModel 1) f y ∧ f y < t' i} :=
    ssubset_iff_subset_ne.2 ⟨fun y hy => ⟨hy.1, hy.2.trans_le hle⟩, fun e =>
      (e ▸ (⟨hx, lt_of_le_of_ne hxI.2 (ht'.regular i x hx)⟩ :
        x ∈ {y | IsCriticalPoint (collarModel 1) f y ∧ f y < t' i}) :
          x ∈ {y | IsCriticalPoint (collarModel 1) f y ∧ f y < t i}).2.not_ge hxI.1⟩
  have := ncard_lt_ncard hsub hfin'
  omega

/-- Points between two numbers at the same place are box points, unless the numbers agree. -/
theorem isBoxPoint_between
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary)
    {m : ℕ} {t t' : Fin (m + 1) → ℝ} (ht : IsMorseSubdivision (collarModel 1) f t)
    (ht' : IsMorseSubdivision (collarModel 1) f t') (i : Fin (m + 1)) {a b : ℝ}
    (ha : min (t i) (t' i) ≤ a) (hb : b ≤ max (t i) (t' i)) (hlt : a < b) :
    ∀ x ∈ f ⁻¹' Icc a b, IsBoxPoint f x := by
  intro x hx
  have hne : i ≠ 0 ∧ i ≠ Fin.last m := by
    constructor <;> rintro rfl
    · simp [ht.first, ht'.first] at ha hb
      linarith
    · simp [ht.last, ht'.last] at ha hb
      linarith
  have hi : 0 < t i ∧ t i < 1 ∧ 0 < t' i ∧ t' i < 1 :=
    ⟨ht.first ▸ ht.strictMono (Fin.pos_iff_ne_zero.2 hne.1),
      ht.last ▸ ht.strictMono (Fin.lt_last_iff_ne_last.2 hne.2),
      ht'.first ▸ ht'.strictMono (Fin.pos_iff_ne_zero.2 hne.1),
      ht'.last ▸ ht'.strictMono (Fin.lt_last_iff_ne_last.2 hne.2)⟩
  refine isBoxPoint_of_not_isCriticalPoint ?_
    (hf.isMorse.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    fun hc => regular_between ht ht' i hc ⟨ha.trans hx.1, hx.2.trans hb⟩
  refine ((collarModel 1).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hbd => ?_
  rcases Canon.MorseExample.boundary_values_bordism hf x hbd with h | h
  · exact (lt_min hi.1 hi.2.2.1).not_ge (h ▸ ha.trans hx.1)
  · exact (max_lt hi.2.1 hi.2.2.2).not_ge (h ▸ hx.2.trans hb)

/-- Over the interval between two numbers at the same place, the components of the slab are those
of both levels. -/
theorem bijective_between (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary)
    {m : ℕ} {t t' : Fin (m + 1) → ℝ} (ht : IsMorseSubdivision (collarModel 1) f t)
    (ht' : IsMorseSubdivision (collarModel 1) f t') (i : Fin (m + 1)) :
    Bijective (componentsInclusion (preimage_mono (f := f) (singleton_subset_iff.2
        (show t i ∈ Icc (min (t i) (t' i)) (max (t i) (t' i)) from
          ⟨min_le_left _ _, le_max_left _ _⟩)))) ∧
      Bijective (componentsInclusion (preimage_mono (f := f) (singleton_subset_iff.2
        (show t' i ∈ Icc (min (t i) (t' i)) (max (t i) (t' i)) from
          ⟨min_le_right _ _, le_max_right _ _⟩)))) := by
  have := bijective_level_components hf.isMorse.1.continuous
    (isBoxPoint_between hf ht ht' i le_rfl le_rfl) min_le_max
  rcases le_total (t i) (t' i) with h | h
  · rw! [min_eq_left h, max_eq_right h] at this ⊢
    exact this
  · rw! [min_eq_right h, max_eq_left h] at this ⊢
    exact this.symm

/-- Extending a slab to both sides over intervals without critical values keeps its components. -/
theorem bijective_slab_extend (hf : Continuous f) {A a b B : ℝ} (hAa : A ≤ a) (hab : a ≤ b)
    (hbB : b ≤ B) [Finite (ConnectedComponents (f ⁻¹' {a}))]
    [Finite (ConnectedComponents (f ⁻¹' {b}))]
    (ha : Bijective (componentsInclusion (preimage_mono (f := f)
      (singleton_subset_iff.2 (right_mem_Icc.2 hAa)))))
    (hb : Bijective (componentsInclusion (preimage_mono (f := f)
      (singleton_subset_iff.2 (left_mem_Icc.2 hbB))))) :
    Bijective (componentsInclusion
      (preimage_mono (f := f) (Icc_subset_Icc hAa hbB : Icc a b ⊆ Icc A B))) := by
  have g₁ := bijective_inclusion_components_of_union (isClosed_Icc.preimage hf)
    (isClosed_Icc.preimage hf) (preimage_mono (f := f) (Icc_subset_Icc_right hbB))
    (preimage_mono (f := f) (Icc_subset_Icc_left hab))
    (fun x hx => (le_total (f x) b).imp (fun h => ⟨hx.1, h⟩) fun h => ⟨h, hx.2⟩)
    (preimage_mono (singleton_subset_iff.2 (right_mem_Icc.2 hab))) _
    (fun x hx => le_antisymm hx.1.2 hx.2.1) hb
  have g₂ := bijective_inclusion_components_of_union (isClosed_Icc.preimage hf)
    (isClosed_Icc.preimage hf) (preimage_mono (f := f) (Icc_subset_Icc_left hAa))
    (preimage_mono (f := f) (Icc_subset_Icc_right (hab.trans hbB)))
    (fun x hx => (le_total a (f x)).imp (fun h => ⟨h, hx.2⟩) fun h => ⟨hx.1, h⟩)
    (preimage_mono (singleton_subset_iff.2 (left_mem_Icc.2 (hab.trans hbB)))) _
    (fun x hx => le_antisymm hx.2.2 hx.1.1) ha
  convert g₂.comp g₁ using 1
  exact funext fun c => (componentsInclusion_comp _ _ c).symm

variable {C : CommFrobeniusAlgebra k}
  {U U' : labelledTensor k C.obj.X X.carrier →ₗ[k] labelledTensor k C.obj.X Y.carrier}

/-- A function on a bordism has at most one operator, whatever subdivision is chosen. -/
theorem IsMorseOperator.unique (h : IsMorseOperator C W f U) (h' : IsMorseOperator C W f U') :
    U = U' := by
  obtain ⟨hf, m, t, ht, _, d₀, d₁, P, hd₀, hd₁, hP0, hP, hU⟩ := h
  obtain ⟨-, m', t', ht', _, e₀, e₁, Q, he₀, he₁, hQ0, hQ, hU'⟩ := h'
  obtain rfl := subdivision_length_eq ht ht'
  have hb := bijective_between hf ht ht'
  let e : ∀ i, ConnectedComponents (f ⁻¹' {t i}) ≃ ConnectedComponents (f ⁻¹' {t' i}) := fun i =>
    (Equiv.ofBijective _ (hb i).1).trans (Equiv.ofBijective _ (hb i).2).symm
  have hspec : ∀ i c, componentsInclusion (preimage_mono (f := f) (singleton_subset_iff.2
        (show t' i ∈ Icc (min (t i) (t' i)) (max (t i) (t' i)) from
          ⟨min_le_right _ _, le_max_right _ _⟩))) (e i c) =
      componentsInclusion (preimage_mono (f := f) (singleton_subset_iff.2
        (show t i ∈ Icc (min (t i) (t' i)) (max (t i) (t' i)) from
          ⟨min_le_left _ _, le_max_left _ _⟩))) c := fun i c =>
    (Equiv.ofBijective _ (hb i).2).apply_symm_apply _
  have hend : ∀ (i : Fin (m + 1)) {Z : Type} [TopologicalSpace Z]
      (d : Z ≃ₜ f ⁻¹' {t i}) (d' : Z ≃ₜ f ⁻¹' {t' i}),
      (∀ z, (d z : W.carrier) = d' z) → ∀ z,
      e i (ConnectedComponents.mk (d z)) = ConnectedComponents.mk (d' z) := by
    intro i Z _ d d' hdd z
    refine (hb i).2.1 ((hspec i _).trans ?_)
    exact congrArg ConnectedComponents.mk (Subtype.ext (hdd z))
  have key : ∀ i a, labelledTensor.mapComponents (e i) (P i a) = Q i a := by
    intro i
    induction i using Fin.induction with
    | zero =>
      intro a
      rw [hP0, hQ0]
      exact labelledTensor.mapComponents_mapHomeomorph d₀ e₀ _
        (hend 0 d₀ e₀ fun z => (hd₀ z).trans (he₀ z).symm) a
    | succ i ih =>
      intro a
      obtain ⟨V, ⟨-, -, -, -, -, hlt, hV⟩, hPV⟩ := hP i
      obtain ⟨V', ⟨-, -, -, -, -, hlt', hV'⟩, hQV⟩ := hQ i
      rw [hPV, hQV, LinearMap.comp_apply, LinearMap.comp_apply, ← ih]
      -- both slabs inside their common enlargement
      let A := min (t i.castSucc) (t' i.castSucc)
      let B := max (t i.succ) (t' i.succ)
      have cross : max (t i.castSucc) (t' i.castSucc) ≤ min (t i.succ) (t' i.succ) := by
        by_contra hcon
        push Not at hcon
        by_cases hcr : ∃ x, IsCriticalPoint (collarModel 1) f x
        · obtain ⟨x₀, hx₀⟩ := hcr
          obtain ⟨z, ⟨hz, hzI⟩, -⟩ := ht.separates.resolve_left (fun h => h.2 x₀ hx₀) i
          obtain ⟨z', ⟨hz', hzI'⟩, -⟩ := ht'.separates.resolve_left (fun h => h.2 x₀ hx₀) i
          rcases max_cases (t i.castSucc) (t' i.castSucc) with ⟨e₁, -⟩ | ⟨e₁, -⟩ <;>
            rcases min_cases (t i.succ) (t' i.succ) with ⟨e₂, -⟩ | ⟨e₂, -⟩ <;>
            rw [e₁, e₂] at hcon
          · linarith [hlt]
          · exact regular_between ht ht' i.succ hz ⟨(min_le_right _ _).trans (by linarith [hzI.1]),
              hzI.2.le.trans (le_max_left _ _)⟩
          · exact regular_between ht ht' i.succ hz' ⟨(min_le_left _ _).trans (by linarith [hzI'.1]),
              hzI'.2.le.trans (le_max_right _ _)⟩
          · linarith [hlt']
        · push Not at hcr
          rcases ht.separates with ⟨rfl, -⟩ | hs
          · obtain rfl := Subsingleton.elim i 0
            have e1 : (0 : Fin 1).succ = Fin.last 1 := rfl
            rw [Fin.castSucc_zero, e1, ht.first, ht'.first, ht.last, ht'.last] at hcon
            norm_num at hcon
          · obtain ⟨x, ⟨hx, -⟩, -⟩ := hs i
            exact hcr x hx
      -- the two slabs have the components of the enlargement
      have hcont := hf.isMorse.1.continuous
      have grow : ∀ (s : Fin (m + 1) → ℝ) (hs : s = t ∨ s = t') (hl : s i.castSucc ≤ s i.succ)
          [Finite (ConnectedComponents (f ⁻¹' {s i.castSucc}))]
          [Finite (ConnectedComponents (f ⁻¹' {s i.succ}))] (h₁ : A ≤ s i.castSucc)
          (h₂ : s i.succ ≤ B),
          Bijective (componentsInclusion
            (preimage_mono (f := f) (Icc_subset_Icc h₁ h₂ : Icc _ _ ⊆ Icc A B))) := by
        intro s hs hl _ _ h₁ h₂
        refine bijective_slab_extend hcont h₁ hl h₂
          (bijective_level_components hcont ?_ h₁).2 (bijective_level_components hcont ?_ h₂).1
        · exact isBoxPoint_between hf ht ht' i.castSucc le_rfl
            (by rcases hs with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _])
        · exact isBoxPoint_between hf ht ht' i.succ
            (by rcases hs with rfl | rfl; exacts [min_le_left _ _, min_le_right _ _]) le_rfl
      have gt := grow t (Or.inl rfl) hlt.le (min_le_left _ _) (le_max_left _ _)
      have gt' := grow t' (Or.inr rfl) hlt'.le (min_le_right _ _) (le_max_right _ _)
      refine IsPieceOperator.transport C (e i.castSucc) (e i.succ)
        ((Equiv.ofBijective _ gt).trans (Equiv.ofBijective _ gt').symm) ?_ ?_ hV hV' (P _ a)
      · intro c
        refine gt'.1 (((Equiv.ofBijective _ gt').apply_symm_apply _).trans ?_)
        have hin : f ⁻¹' Icc (min (t i.castSucc) (t' i.castSucc))
            (max (t i.castSucc) (t' i.castSucc)) ⊆ f ⁻¹' Icc A B :=
          preimage_mono (Icc_subset_Icc le_rfl
            (cross.trans ((min_le_left _ _).trans (le_max_left _ _))))
        have := congrArg (componentsInclusion hin) (hspec i.castSucc c).symm
        rw [componentsInclusion_comp, componentsInclusion_comp] at this
        show componentsInclusion _ (componentsInclusion _ c) =
          componentsInclusion _ (componentsInclusion _ _)
        rw [componentsInclusion_comp, componentsInclusion_comp]
        exact this
      · intro c
        refine gt'.1 (((Equiv.ofBijective _ gt').apply_symm_apply _).trans ?_)
        have hin : f ⁻¹' Icc (min (t i.succ) (t' i.succ))
            (max (t i.succ) (t' i.succ)) ⊆ f ⁻¹' Icc A B :=
          preimage_mono (Icc_subset_Icc
            (((min_le_left _ _).trans (le_max_left _ _)).trans cross) le_rfl)
        have := congrArg (componentsInclusion hin) (hspec i.succ c).symm
        rw [componentsInclusion_comp, componentsInclusion_comp] at this
        show componentsInclusion _ (componentsInclusion _ c) =
          componentsInclusion _ (componentsInclusion _ _)
        rw [componentsInclusion_comp, componentsInclusion_comp]
        exact this
  refine LinearMap.ext fun a => labelledTensor.mapHomeomorph_injective e₁ ?_
  rw [← LinearMap.comp_apply (f := labelledTensor.mapHomeomorph e₁) (g := U'), ← hU', ← key, hU]
  exact (labelledTensor.mapComponents_mapHomeomorph d₁ e₁ _
    (hend (Fin.last m) d₁ e₁ fun z => (hd₁ z).trans (he₁ z).symm) (U a)).symm

end Subdivisions

end Canon.TQFT
