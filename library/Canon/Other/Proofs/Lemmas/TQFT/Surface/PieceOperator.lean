import Canon.Other.Proofs.Lemmas.Manifold.Pants.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Colouring.LabelledModel
import Canon.Other.Proofs.Lemmas.TQFT.Morse.Operator
import Canon.Other.Proofs.TQFT.BordismCategory
import Canon.Other.Proofs.TQFT.Pants
import Canon.Other.Proofs.TQFT.Disc

/-!
# Piece operators of elementary bordisms

A bordism that is, up to diffeomorphisms of its ends, cylinders beside one connected bordism has
the components asked of a piece operator: the cylinders join one circle to one circle each, and
the circles of the connected bordism lie in one further component.

## Main results

* `actsByPiece_sum`: cylinders beside a connected space;
* `exists_actsByPiece_of_homMk_eq`: bordisms equal to such a model in the category of bordisms.
-/

open Set Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Canon.TQFT

universe u v

variable {k : Type u} [CommRing k] (C : CommFrobeniusAlgebra k) {r p q : ℕ}

section Components

variable {M N S : Type v} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace S]
  [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]
  {i : M → S} {j : N → S} {hi : Continuous i} {hj : Continuous j}

omit [Finite (ConnectedComponents M)] in
/-- The inclusion at one height of a product with a connected space is bijective on components. -/
theorem bijective_connectedComponentsMap_prodMk {I : Type*} [TopologicalSpace I]
    [PreconnectedSpace I] (s : I) :
    Bijective ((continuous_id.prodMk continuous_const :
      Continuous fun x : M ↦ (x, s)).connectedComponentsMap) := by
  refine ⟨LeftInverse.injective (g := continuous_fst.connectedComponentsMap) fun c ↦ ?_,
    fun c ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp [Continuous.connectedComponentsMap_mk]
  · obtain ⟨⟨x, s'⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ⟨ConnectedComponents.mk x, ?_⟩
    rw [Continuous.connectedComponentsMap_mk, ConnectedComponents.coe_eq_coe']
    exact ((isPreconnected_range (f := fun t : I ↦ (x, t)) (by fun_prop)).subset_connectedComponent
      (mem_range_self s')) (mem_range_self s)

variable {M₁ N₁ S₁ : Type v} [TopologicalSpace M₁] [TopologicalSpace N₁] [TopologicalSpace S₁]
  [Finite (ConnectedComponents M₁)] [Finite (ConnectedComponents N₁)] [ConnectedSpace S₁]
  {i₁ : M₁ → S₁} {j₁ : N₁ → S₁}

omit [Finite (ConnectedComponents M)] [Finite (ConnectedComponents M₁)] in
/-- The components of a sum map are those of its two parts. -/
theorem sumComponentsEquiv_sumMap {T T₁ : Type v} [TopologicalSpace T] [TopologicalSpace T₁]
    {a : M → T} {a₁ : M₁ → T₁} (ha : Continuous a) (ha₁ : Continuous a₁)
    (c : ConnectedComponents (M ⊕ M₁)) :
    Labelling.sumComponentsEquiv T T₁ ((ha.sumMap ha₁).connectedComponentsMap c) =
      Sum.map ha.connectedComponentsMap ha₁.connectedComponentsMap
        (Labelling.sumComponentsEquiv M M₁ c) := by
  obtain ⟨x | x, rfl⟩ := ConnectedComponents.surjective_coe c <;>
    simp [Labelling.sumComponentsEquiv, Continuous.connectedComponentsMap_mk,
      Continuous.connectedComponentsLift_apply_coe]

/-- Cylinders beside a connected space act by the piece of the connected space. -/
theorem actsByPiece_sum {T : Type v} [TopologicalSpace T] {a b : M → T}
    (ha : Continuous a) (hb : Continuous b) (ha' : Bijective ha.connectedComponentsMap)
    (hab : hb.connectedComponentsMap = ha.connectedComponentsMap)
    (hi₁ : Continuous i₁) (hj₁ : Continuous j₁) (hr : componentCount M = r)
    (hp : componentCount M₁ = p) (hq : componentCount N₁ = q) (hpq : p + q ≠ 0)
    (op : ⨂[k]^p C.obj.X →ₗ[k] ⨂[k]^q C.obj.X)
    {U₁ : labelledTensor k C.obj.X M₁ →ₗ[k] labelledTensor k C.obj.X N₁} (φ₁ : Labelling M₁)
    (ψ₁ : Labelling N₁)
    (hU₁ : ∀ v, (U₁ v).1 ψ₁ =
      TensorPower.cast k C.obj.X hq.symm (op (TensorPower.cast k C.obj.X hp (v.1 φ₁)))) :
    ActsByPiece C (ha.sumMap hi₁) (hb.sumMap hj₁) r p q op
      ((labelledTensor.sumEquiv k C.obj.X M N₁).toLinearMap ∘ₗ
        LinearMap.lTensor (labelledTensor k C.obj.X M) U₁ ∘ₗ
          (labelledTensor.sumEquiv k C.obj.X M M₁).symm.toLinearMap) := by
  have : Finite (ConnectedComponents T) := .of_equiv _ (Equiv.ofBijective _ ha')
  have hT : componentCount T = r := (Nat.card_congr (Equiv.ofBijective _ ha')).symm.trans hr
  have : Unique (ConnectedComponents S₁) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (Classical.arbitrary S₁))
  have hS₁ : componentCount S₁ = 1 := Nat.card_unique
  let φ₀ := Classical.arbitrary (Labelling M)
  let σ₀ := Labelling.mapComponents (Equiv.ofBijective _ ha') φ₀
  refine ⟨by rw [Labelling.componentCount_sum, hT, hS₁, if_neg hpq],
    by rw [Labelling.componentCount_sum, hr, hp], by rw [Labelling.componentCount_sum, hr, hq],
    Labelling.append φ₀ φ₁, Labelling.append φ₀ ψ₁,
    Labelling.append σ₀ (Classical.arbitrary (Labelling S₁)), fun x ↦ ?_, fun x ↦ ?_, fun v ↦ ?_⟩
  rotate_left 2
  · obtain ⟨w, rfl⟩ := (labelledTensor.sumEquiv k C.obj.X M M₁).surjective v
    subst hr hp hq
    simp only [TensorPower.cast_refl, LinearEquiv.refl_apply] at hU₁
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Submodule.coe_add, Pi.add_apply, hu, hv]
    | tmul u v => simp [labelledTensor.sumEquiv_tmul_apply, hU₁]
  all_goals
    obtain ⟨x' | x', rfl⟩ :=
      (finSumFinEquiv.trans (finCongr (Labelling.componentCount_sum _ _).symm)).surjective x
  all_goals
    simp only [Labelling.append, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply]
    erw [sumComponentsEquiv_sumMap]
    simp [Labelling.mapComponents, σ₀, hab, hr, hT, Equiv.ofBijective_symm_apply_apply]
    all_goals first | exact ha | exact hb | exact hi₁ | exact hj₁ | skip
  all_goals first
    | exact hr ▸ x'.isLt.le
    | exact Fin.ext (Nat.lt_one_iff.1 ((Fin.isLt _).trans_eq hS₁))

omit [ConnectedSpace S₁] in
/-- Every map of tensor powers is the value of a map of labelled tensors at labellings. -/
theorem exists_apply_eq (hp : componentCount M₁ = p) (hq : componentCount N₁ = q)
    (op : ⨂[k]^p C.obj.X →ₗ[k] ⨂[k]^q C.obj.X) :
    ∃ (U₁ : labelledTensor k C.obj.X M₁ →ₗ[k] labelledTensor k C.obj.X N₁) (φ₁ : Labelling M₁)
      (ψ₁ : Labelling N₁), ∀ v, (U₁ v).1 ψ₁ =
        TensorPower.cast k C.obj.X hq.symm (op (TensorPower.cast k C.obj.X hp (v.1 φ₁))) :=
  ⟨(labelledTensor.evalEquiv (Classical.arbitrary (Labelling N₁))).symm.toLinearMap ∘ₗ
      (TensorPower.cast k C.obj.X hq.symm).toLinearMap ∘ₗ op ∘ₗ
        (TensorPower.cast k C.obj.X hp).toLinearMap ∘ₗ
          (labelledTensor.evalEquiv (Classical.arbitrary (Labelling M₁))).toLinearMap,
    _, _, fun _ ↦ (labelledTensor.evalEquiv _).apply_symm_apply _⟩

end Components

section Bordisms

variable {X Y : ClosedOrientedManifold 1} (W : Bordism X Y)

/-- The incoming end is mapped continuously into a bordism. -/
theorem continuous_inEnd : Continuous fun x ↦ W.inCollar (x, 0) :=
  W.isOpenEmbedding_inCollar.continuous.comp (continuous_id.prodMk continuous_const)

/-- The outgoing end is mapped continuously into a bordism. -/
theorem continuous_outEnd : Continuous fun y ↦ W.outCollar (y, 0) :=
  W.isOpenEmbedding_outCollar.continuous.comp (continuous_id.prodMk continuous_const)

end Bordisms

/-- Transport along the components of a homeomorphism is transport along the homeomorphism. -/
theorem labelledTensor.mapComponents_componentsEquiv {A : Type*} [AddCommGroup A] [Module k A]
    {M N : Type v} [TopologicalSpace M] [TopologicalSpace N] [Finite (ConnectedComponents M)]
    [Finite (ConnectedComponents N)] (d : M ≃ₜ N) (x : labelledTensor k A M) :
    labelledTensor.mapComponents (Labelling.componentsEquiv d) x =
      labelledTensor.mapHomeomorph d x := by
  conv_lhs => rw [← labelledTensor.mapHomeomorph_refl x]
  exact labelledTensor.mapComponents_mapHomeomorph (Homeomorph.refl _) d _
    (fun y ↦ by simp [Labelling.componentsEquiv, Continuous.connectedComponentsMap_mk]) x

/-- An operator acting by a piece, carried along homeomorphisms of the ends and of the slab, acts by
the piece. -/
theorem ActsByPiece.mapHomeomorph {M N S M' N' S' : Type v} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace S] [TopologicalSpace M'] [TopologicalSpace N']
    [TopologicalSpace S'] [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]
    [Finite (ConnectedComponents M')] [Finite (ConnectedComponents N')] {i : M → S} {j : N → S}
    {hi : Continuous i} {hj : Continuous j} {i' : M' → S'} {j' : N' → S'} {hi' : Continuous i'}
    {hj' : Continuous j'} (dM : M ≃ₜ M') (dN : N ≃ₜ N') (dS : S ≃ₜ S')
    (hM : ∀ x, dS (i x) = i' (dM x)) (hN : ∀ y, dS (j y) = j' (dN y))
    {op : ⨂[k]^p C.obj.X →ₗ[k] ⨂[k]^q C.obj.X}
    {U : labelledTensor k C.obj.X M →ₗ[k] labelledTensor k C.obj.X N}
    (h : ActsByPiece C hi hj r p q op U) :
    ActsByPiece C hi' hj' r p q op
      (labelledTensor.mapHomeomorph dN ∘ₗ U ∘ₗ labelledTensor.mapHomeomorph dM.symm) := by
  obtain ⟨U', hU', he⟩ := ActsByPiece.transport C (hi' := hi') (hj' := hj')
    (Labelling.componentsEquiv dM) (Labelling.componentsEquiv dN) (Labelling.componentsEquiv dS)
    (fun c ↦ by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      simp [Labelling.componentsEquiv, Continuous.connectedComponentsMap_mk, hM])
    (fun c ↦ by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      simp [Labelling.componentsEquiv, Continuous.connectedComponentsMap_mk, hN]) h
  convert hU' using 1
  refine LinearMap.ext fun v ↦ ?_
  have := he (labelledTensor.mapHomeomorph dM.symm v)
  rw [labelledTensor.mapComponents_componentsEquiv, labelledTensor.mapComponents_componentsEquiv,
    labelledTensor.mapHomeomorph_mapHomeomorph_symm] at this
  exact this

/-- Piece operators are carried along homeomorphisms of the ends and of the slab. -/
theorem ActsByPiece.exists_of_homeomorph {M N S M' N' S' : Type v} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace S] [TopologicalSpace M'] [TopologicalSpace N']
    [TopologicalSpace S'] [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]
    [Finite (ConnectedComponents M')] [Finite (ConnectedComponents N')] {i : M → S} {j : N → S}
    {hi : Continuous i} {hj : Continuous j} {i' : M' → S'} {j' : N' → S'} {hi' : Continuous i'}
    {hj' : Continuous j'} (dM : M ≃ₜ M') (dN : N ≃ₜ N') (dS : S ≃ₜ S')
    (hM : ∀ x, dS (i x) = i' (dM x)) (hN : ∀ y, dS (j y) = j' (dN y))
    {op : ⨂[k]^p C.obj.X →ₗ[k] ⨂[k]^q C.obj.X}
    {U : labelledTensor k C.obj.X M →ₗ[k] labelledTensor k C.obj.X N}
    (h : ActsByPiece C hi hj r p q op U) :
    ∃ U', ActsByPiece C hi' hj' r p q op U' :=
  ⟨_, h.mapHomeomorph C dM dN dS hM hN⟩

/-- A bordism which is, up to diffeomorphisms of the ends, cylinders beside a connected bordism
acts by the piece of that bordism. -/
theorem actsByPiece_of_homMk_eq {X Y R M₁ N₁ : Bord 1}
    (W : Bordism X.manifold Y.manifold) (K : Bordism M₁.manifold N₁.manifold)
    [ConnectedSpace K.carrier] {σ₀ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (R ⊗ M₁).manifold.carrier}
    {hσ₀} {σ₁ : (R ⊗ N₁).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.manifold.carrier} {hσ₁}
    (he : Bord.homMk W =
      Bord.ofDiffeomorph σ₀ hσ₀ ≫ (R ◁ Bord.homMk K) ≫ Bord.ofDiffeomorph σ₁ hσ₁)
    (hp : componentCount M₁.manifold.carrier = p) (hq : componentCount N₁.manifold.carrier = q)
    (hpq : p + q ≠ 0) (op : ⨂[k]^p C.obj.X →ₗ[k] ⨂[k]^q C.obj.X)
    {U₁ : labelledTensor k C.obj.X M₁.manifold.carrier →ₗ[k]
      labelledTensor k C.obj.X N₁.manifold.carrier}
    (φ₁ : Labelling M₁.manifold.carrier) (ψ₁ : Labelling N₁.manifold.carrier)
    (hU₁ : ∀ v, (U₁ v).1 ψ₁ =
      TensorPower.cast k C.obj.X hq.symm (op (TensorPower.cast k C.obj.X hp (v.1 φ₁)))) :
    ActsByPiece C (continuous_inEnd W) (continuous_outEnd W)
      (componentCount R.manifold.carrier) p q op
      (labelledTensor.mapHomeomorph σ₁.toHomeomorph ∘ₗ
        ((labelledTensor.sumEquiv k C.obj.X R.manifold.carrier N₁.manifold.carrier).toLinearMap ∘ₗ
          LinearMap.lTensor (labelledTensor k C.obj.X R.manifold.carrier) U₁ ∘ₗ
            (labelledTensor.sumEquiv k C.obj.X R.manifold.carrier
              M₁.manifold.carrier).symm.toLinearMap) ∘ₗ
          labelledTensor.mapHomeomorph σ₀.toHomeomorph) := by
  let c := Bordism.cylinder (Diffeomorph.refl (𝓡 1) R.manifold.carrier ∞)
    (isOrientationPreserving_id R.manifold.orientation)
  have he' : Bord.homMk W = Bord.homMk (((c.sum K).postcomp σ₁ hσ₁).precomp σ₀ hσ₀) := by
    rw [he, show R ◁ Bord.homMk K = Bord.homMk (c.sum K) from rfl]
    exact (congrArg _ (Bord.homMk_comp_ofDiffeomorph _ σ₁ hσ₁)).trans
      (Bord.ofDiffeomorph_comp_homMk _ σ₀ hσ₀)
  obtain ⟨Φ, -, hi, ho⟩ := Bord.homMk_eq_iff.1 he'.symm
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hbot : Continuous fun x : R.manifold.carrier ↦ (x, (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)) :=
    continuous_id.prodMk continuous_const
  have htop : Continuous fun x : R.manifold.carrier ↦ (x, (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)) :=
    continuous_id.prodMk continuous_const
  have hab : htop.connectedComponentsMap = hbot.connectedComponentsMap := funext fun x ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      ConnectedComponents.coe_eq_coe']
    exact ((isPreconnected_range (f := fun t : Icc (0 : ℝ) 1 ↦ (x, t))
      (by fun_prop)).subset_connectedComponent (mem_range_self _)) (mem_range_self _)
  have h0 : ∀ x, c.inCollar (x, 0) = (x, (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)) := fun x ↦
    Manifold.cylinderCollarBot_zero x
  have h1 : ∀ x, c.outCollar (x, 0) = (x, (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)) := fun x ↦
    Manifold.cylinderCollarTop_zero x
  refine ActsByPiece.mapHomeomorph C (hi := hbot.sumMap (continuous_inEnd K))
    (hj := htop.sumMap (continuous_outEnd K)) σ₀.toHomeomorph.symm σ₁.toHomeomorph Φ.toHomeomorph
    (fun x ↦ ?_) (fun y ↦ ?_) (actsByPiece_sum C hbot htop
      (bijective_connectedComponentsMap_prodMk _) hab (continuous_inEnd K) (continuous_outEnd K)
      rfl hp hq hpq op φ₁ ψ₁ hU₁)
  · refine (congrArg Φ ?_).trans (hi (σ₀.symm x)).eq_of_nhds
    show _ = (c.sum K).inCollar (σ₀ (σ₀.symm x), 0)
    rw [σ₀.apply_symm_apply]
    rcases x with x | x
    exacts [congrArg Sum.inl (h0 x).symm, rfl]
  · refine (congrArg Φ ?_).trans (ho (σ₁ y)).eq_of_nhds
    show _ = (c.sum K).outCollar (σ₁.symm (σ₁ y), 0)
    rw [σ₁.symm_apply_apply]
    rcases y with y | y
    exacts [congrArg Sum.inl (h1 y).symm, rfl]

/-- A bordism which is, up to diffeomorphisms of the ends, cylinders beside a connected bordism
has the components of a piece. -/
theorem exists_actsByPiece_of_homMk_eq {X Y R M₁ N₁ : Bord 1}
    (W : Bordism X.manifold Y.manifold) (K : Bordism M₁.manifold N₁.manifold)
    [ConnectedSpace K.carrier] {σ₀ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (R ⊗ M₁).manifold.carrier}
    {hσ₀} {σ₁ : (R ⊗ N₁).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.manifold.carrier} {hσ₁}
    (he : Bord.homMk W =
      Bord.ofDiffeomorph σ₀ hσ₀ ≫ (R ◁ Bord.homMk K) ≫ Bord.ofDiffeomorph σ₁ hσ₁)
    (hp : componentCount M₁.manifold.carrier = p) (hq : componentCount N₁.manifold.carrier = q)
    (hpq : p + q ≠ 0) (op : ⨂[k]^p C.obj.X →ₗ[k] ⨂[k]^q C.obj.X) :
    ∃ U, ActsByPiece C (continuous_inEnd W) (continuous_outEnd W)
      (componentCount R.manifold.carrier) p q op U :=
  let ⟨_, φ₁, ψ₁, hU₁⟩ := exists_apply_eq C hp hq op
  ⟨_, actsByPiece_of_homMk_eq C W K he hp hq hpq op φ₁ ψ₁ hU₁⟩

/-- A bordism in the class of a diffeomorphism acts by cylinders alone: it
transports along the diffeomorphism. -/
theorem actsByPiece_of_homMk_eq_ofDiffeomorph {X Y : Bord 1}
    (W : Bordism X.manifold Y.manifold) {σ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.manifold.carrier}
    {hσ} (he : Bord.homMk W = Bord.ofDiffeomorph σ hσ) :
    ActsByPiece C (continuous_inEnd W) (continuous_outEnd W)
      (componentCount X.manifold.carrier) 0 0 LinearMap.id
      (labelledTensor.mapHomeomorph σ.toHomeomorph) := by
  obtain ⟨Φ, -, hi, ho⟩ :=
    (Bord.homMk_eq_iff (W := Bordism.cylinder σ hσ) (W' := W)).1 he.symm
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hbot : Continuous fun x : X.manifold.carrier ↦ (x, (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)) :=
    continuous_id.prodMk continuous_const
  have htop : Continuous fun x : X.manifold.carrier ↦ (x, (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)) :=
    continuous_id.prodMk continuous_const
  let e := Equiv.ofBijective _ (bijective_connectedComponentsMap_prodMk
    (M := X.manifold.carrier) (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1))
  let φ := Classical.arbitrary (Labelling X.manifold.carrier)
  have hU : ActsByPiece C hbot htop (componentCount X.manifold.carrier) 0 0 LinearMap.id
      (LinearMap.id : labelledTensor k C.obj.X X.manifold.carrier →ₗ[k] _) :=
    ⟨by simpa using (Nat.card_congr e).symm, rfl, rfl, φ, φ, Labelling.mapComponents e φ,
      fun x ↦ by simp [Labelling.mapComponents, e, x.isLt.le],
    fun x ↦ by
      have hx : htop.connectedComponentsMap (φ x) = hbot.connectedComponentsMap (φ x) := by
        obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (φ x)
        rw [← hy, Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
          ConnectedComponents.coe_eq_coe']
        exact ((isPreconnected_range (f := fun t : Icc (0 : ℝ) 1 ↦ (y, t))
          (by fun_prop)).subset_connectedComponent (mem_range_self _)) (mem_range_self _)
      simp [hx, Labelling.mapComponents, e, x.isLt.le],
    fun v ↦ by simp⟩
  have key := hU.mapHomeomorph C (hi' := continuous_inEnd W) (hj' := continuous_outEnd W)
    (Homeomorph.refl _) σ.toHomeomorph Φ.toHomeomorph (fun x ↦ ?_) fun y ↦ ?_
  · convert key using 1
    exact LinearMap.ext fun v ↦ by simp [labelledTensor.mapHomeomorph_refl]
  · exact (congrArg Φ (Manifold.cylinderCollarBot_zero x).symm).trans (hi x).eq_of_nhds
  · refine (congrArg Φ ?_).trans (ho (σ y)).eq_of_nhds
    show _ = Manifold.cylinderCollarTop X.manifold.carrier (σ.symm (σ y), 0)
    rw [σ.symm_apply_apply, Manifold.cylinderCollarTop_zero]

/-- A bordism in the class of a diffeomorphism has the components of cylinders alone. -/
theorem exists_actsByPiece_of_homMk_eq_ofDiffeomorph {X Y : Bord 1}
    (W : Bordism X.manifold Y.manifold) {σ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.manifold.carrier}
    {hσ} (he : Bord.homMk W = Bord.ofDiffeomorph σ hσ) :
    ∃ U, ActsByPiece C (continuous_inEnd W) (continuous_outEnd W)
      (componentCount X.manifold.carrier) 0 0 LinearMap.id U :=
  ⟨_, actsByPiece_of_homMk_eq_ofDiffeomorph C W he⟩

theorem componentCount_circle : componentCount circle.carrier = 1 :=
  have := uniqueOfSubsingleton (ConnectedComponents.mk (Classical.arbitrary circle.carrier))
  Nat.card_unique

theorem componentCount_circle_disjointUnion_circle :
    componentCount (circle.disjointUnion circle).carrier = 2 :=
  (Labelling.componentCount_sum _ _).trans (by rw [componentCount_circle])

theorem componentCount_empty : componentCount (ClosedOrientedManifold.empty 1).carrier = 0 :=
  have : IsEmpty (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :=
    ConnectedComponents.surjective_coe.isEmpty
  Nat.card_of_isEmpty

end Canon.TQFT
