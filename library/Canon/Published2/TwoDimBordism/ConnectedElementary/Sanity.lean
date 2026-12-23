/-
Tests for connected elementary cobordisms of dimension two.
-/
import Canon.Lemmas.Bordism.ElementaryCount
import Canon.Lemmas.Bordism.ElementaryPiece
import Canon.Lemmas.Bordism.Generation
import Canon.Lemmas.Bordism.GeometricSplit
import Canon.Lemmas.Bordism.MorseModelsPants
import Canon.Lemmas.Bordism.MorseNormalise
import Canon.Published2.TwoDimBordism.ConnectedElementary
import Canon.Published2.TwoDimBordism.Generator

/-!
# Tests for `Canon.Published2.TwoDimBordism.ConnectedElementary`

The classification: up to orientation-preserving diffeomorphisms of the two ends, the connected
elementary cobordisms are the disc and the pair of pants, each read in both directions.

What is none: a morphism from an object to itself, in particular the cylinder, which is connected
and has a Morse function without critical points; and the pair of pants beside a cylinder, which
has a Morse function with one critical point and is not connected.
-/

namespace Published2.TwoDimBordism.ConnectedElementarySanity

open CategoryTheory MonoidalCategory BordismB Set
open scoped Manifold ContDiff

variable {M N A B : ClosedOrientedManifold 1}

/-! ### The generators -/

/-- A connected surface with a normalised Morse function that has a single critical point
represents a connected elementary cobordism. -/
theorem isConnectedElementary_of_isMorseOn {W : BordismB M N} (hW : ConnectedSpace W.carrier)
    {f : W.carrier → ℝ} (h : IsMorseOn W f 0 1) {p : W.carrier} (hp : criticalSet W f = {p}) :
    IsConnectedElementary (Hom.mk W : M ⟶ N) := by
  obtain ⟨F, rfl⟩ := h.exists_adaptedMorseFunction (by rw [hp]; exact injOn_singleton _ _)
  refine ⟨W, F, hW, ⟨p, (hp ▸ mem_singleton p : p ∈ criticalSet W F.toFun), fun y hy => ?_⟩, rfl⟩
  exact (hp ▸ (hy : y ∈ criticalSet W F.toFun) : y ∈ ({p} : Set W.carrier))

/-- The disc and the pair of pants, each read in both directions, are connected elementary
cobordisms. -/
theorem isConnectedElementary_of_isGenerator {f : M ⟶ N} (hf : IsGenerator f) :
    IsConnectedElementary f := by
  cases hf with
  | pants =>
    obtain ⟨F, p, σ, hF, hp, -⟩ :=
      exists_isMorseOn_pants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    exact isConnectedElementary_of_isMorseOn connectedSpace_pants hF hp
  | disc =>
    obtain ⟨F, p, hF, hp, -⟩ :=
      exists_isMorseOn_disc (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    exact isConnectedElementary_of_isMorseOn connectedSpace_disc hF hp
  | copants =>
    obtain ⟨F, p, hF, hp, -⟩ :=
      exists_isMorseOn_copants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    exact isConnectedElementary_of_isMorseOn connectedSpace_copants hF hp
  | cap =>
    obtain ⟨F, p, hF, hp, -⟩ :=
      exists_isMorseOn_cap (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    exact isConnectedElementary_of_isMorseOn connectedSpace_cap hF hp

/-! ### The choice of the surface -/

/-- A Morse function is carried along an equivalence of surfaces, with its critical points. -/
theorem exists_adaptedMorseFunction_of_equiv {W W' : BordismB M N} (h : W.Equiv W')
    (F : AdaptedMorseFunction W) : ∃ (F' : AdaptedMorseFunction W') (ψ : W'.carrier ≃ₜ W.carrier),
      ∀ y, Manifold.IsCriticalPoint (𝓡∂ 2) F'.toFun y ↔
        Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun (ψ y) := by
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := h
  have hloc : ∀ y, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ψ.symm y :=
    fun y => ψ.symm.isLocalDiffeomorph y
  have hc : ∀ y, Manifold.IsCriticalPoint (𝓡∂ 2) (F.toFun ∘ ψ.symm) y ↔
      Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun (ψ.symm y) := fun y =>
    Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hloc y)
      (F.contMDiff_toFun.mdifferentiableAt (by simp))
  have hint : ∀ y, Manifold.IsCriticalPoint (𝓡∂ 2) (F.toFun ∘ ψ.symm) y →
      (𝓡∂ 2).IsInteriorPoint y := fun y hy =>
    ((hloc y).isInteriorPoint_iff (by simp)).2 (F.isInteriorPoint _ ((hc y).1 hy))
  have hends : ∀ {X : ClosedOrientedManifold 1} (c : EuclideanHalfSpace 1 × X.carrier → W.carrier)
      (c' : EuclideanHalfSpace 1 × X.carrier → W'.carrier) {δ : ℝ}, 0 < δ →
      (∀ p, p.1.1 0 < δ → ψ (c p) = c' p) →
      ψ.symm ⁻¹' (c '' {p | p.1.1 0 = 0}) = c' '' {p | p.1.1 0 = 0} := by
    intro X c c' δ hδ hcc
    ext y
    constructor
    · rintro ⟨p, hp, hpy⟩
      exact ⟨p, hp, by rw [← hcc p (hp.trans_lt hδ), hpy, ψ.apply_symm_apply]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, by rw [← hcc p (hp.trans_lt hδ), ψ.symm_apply_apply]⟩
  exact ⟨{ toFun := F.toFun ∘ ψ.symm
           contMDiff_toFun := F.contMDiff_toFun.comp ψ.symm.contMDiff
           preimage_zero := by
             rw [preimage_comp, F.preimage_zero]
             exact hends _ _ hε hin
           preimage_one := by
             rw [preimage_comp, F.preimage_one]
             exact hends _ _ hε' hout
           mem_Icc := fun y => F.mem_Icc _
           nondegenerate := fun y hy =>
             (Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hloc y)
               (Filter.Eventually.of_forall fun z => F.contMDiff_toFun z) (hint y hy)
               (F.isInteriorPoint _ ((hc y).1 hy))).2 (F.nondegenerate _ ((hc y).1 hy))
           isInteriorPoint := hint
           injOn := fun y hy y' hy' he =>
             ψ.symm.injective (F.injOn ((hc y).1 hy) ((hc y').1 hy') he) },
    ψ.symm.toHomeomorph, hc⟩

/-- Every surface that represents a connected elementary cobordism is connected and has a Morse
function with exactly one critical point. -/
theorem connectedSpace_and_exists_adaptedMorseFunction {W : BordismB M N}
    (h : IsConnectedElementary (Hom.mk W : M ⟶ N)) : ConnectedSpace W.carrier ∧
      ∃ F : AdaptedMorseFunction W, ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun x := by
  obtain ⟨W', F', hW', ⟨p, hp, huniq⟩, e⟩ := h
  obtain ⟨F, ψ, hF⟩ := exists_adaptedMorseFunction_of_equiv (Hom.mk_eq_mk_iff.1 e) F'
  refine ⟨ψ.symm.surjective.connectedSpace ψ.symm.continuous, F, ψ.symm p, ?_, fun y hy => ?_⟩
  · exact (hF _).2 (by rwa [ψ.apply_symm_apply])
  · exact (ψ.eq_symm_apply).2 (huniq _ ((hF y).1 hy))

/-! ### The classification -/

/-- The class of an elementary piece is a generator. -/
theorem isGenerator_of_isElementaryPiece {ε₁ ε₂ : ℝ} {P : BordismB A B}
    (hP : IsElementaryPiece ε₁ ε₂ P) : IsGenerator (Hom.mk P) := by
  cases hP
  exacts [.disc, .cap, .pants, .copants]

/-- Adding the cylinder over an empty manifold changes a morphism by isomorphisms that are
attached to diffeomorphisms. -/
theorem exists_isGeometric_whiskerLeft [IsEmpty M.carrier] (g : A ⟶ B) :
    ∃ (e : M ⊗ A ≅ A) (e' : B ≅ M ⊗ B), IsGeometric e ∧ IsGeometric e' ∧
      M ◁ g = e.hom ≫ g ≫ e'.hom := by
  let d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (𝟙_ (ClosedOrientedManifold 1)).carrier :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun x => isEmptyElim x
      contMDiff_invFun := fun x => isEmptyElim x }
  have hd : M.orientation.Preserves (𝟙_ (ClosedOrientedManifold 1)).orientation d :=
    fun x => isEmptyElim x
  have hu := isGeometric_isoOfDiffeo d hd
  refine ⟨whiskerRightIso (ClosedOrientedManifold.isoOfDiffeo d hd) A ≪≫ λ_ A,
    (whiskerRightIso (ClosedOrientedManifold.isoOfDiffeo d hd) B ≪≫ λ_ B).symm,
    (hu.whiskerRight A).trans (isGeometric_leftUnitor A),
    ((hu.whiskerRight B).trans (isGeometric_leftUnitor B)).symm, ?_⟩
  rw [Iso.symm_hom, Iso.trans_hom, ← Category.assoc, Iso.eq_comp_inv]
  simp [whisker_exchange_assoc]

/-- A connected surface with a normalised Morse function that has a single critical point is one
of the four generators, up to diffeomorphisms of its ends. -/
theorem exists_isGenerator {W : BordismB M N} (hconn : ConnectedSpace W.carrier)
    {f : W.carrier → ℝ} {a b : ℝ} (h : IsMorseOn W f a b) {p : W.carrier}
    (hp : criticalSet W f = {p}) :
    ∃ (A B : ClosedOrientedManifold 1) (e : M ≅ A) (g : A ⟶ B) (e' : B ≅ N),
      IsGeometric e ∧ IsGenerator g ∧ IsGeometric e' ∧ Hom.mk W = e.hom ≫ g ≫ e'.hom := by
  obtain ⟨X, hX, hcharts⟩ := h.exists_isGradientLike
  have hpc : p ∈ criticalSet W f := by rw [hp]; rfl
  have hpb : f p < b := (h.mem_Ioo p (h.not_mem_boundary_of_mem_criticalSet hpc)).2
  obtain ⟨t, hpt, htb⟩ := exists_between hpb
  obtain ⟨χ, r, ε₁, ε₂, hχ⟩ := hcharts p hpc
  have hW : BordismB.IsElementary W f X χ p a b r ε₁ ε₂ t :=
    { isMorseOn := h
      isGradientLike := hX
      isMorseChart := hχ
      mem_criticalSet := hpc
      lt := hpt
      le := htb.le
      eq_of_le := fun x hx _ => by rw [hp] at hx; exact hx }
  obtain ⟨L, E, F, XE, χE, pE, χ', r', η, ζ, hmodel, hE, hW', hc, hη, hζ, haη, hηt, hH, hdef,
    hatt⟩ := hW.hasModel
  obtain ⟨W', j₁, j₂, f', hglue, hf', hcount, -⟩ :=
    hE.exists_isGluing hW' htb hc hη hζ haη hηt hH hdef hatt
  have h0 : criticalSet W' f' = ∅ := by
    refine (Set.ncard_eq_zero hf'.finite_criticalSet).1 (hcount 0 ?_)
    rw [hp, Set.ncard_singleton]
  obtain ⟨ψ, hψ, e⟩ := hf'.exists_equiv_ofDiffeo h0
  cases hmodel with
  | @intro M₁ S L₀ P hP φ hφ pP =>
  -- the surface is the disjoint union of a cylinder and a piece, up to its parametrisation
  have hWE : (Hom.mk W : M ⟶ N) =
      Hom.ofDiffeo φ hφ ≫ (M₁ ◁ (Hom.mk P : S ⟶ L₀)) ≫ Hom.ofDiffeo ψ hψ := by
    have h₁ := Hom.mk_comp_mk_eq_of_isGluing hglue
    rw [Hom.mk_eq_mk e, ← Hom.ofDiffeo_comp_mk, Hom.comp_assoc] at h₁
    exact h₁.symm
  have hequiv : W.Equiv ((((cylinder M₁).sum P).relabelOut ψ hψ).relabelIn φ hφ) := by
    refine Hom.mk_eq_mk_iff.1 (hWE.trans ?_)
    rw [← Hom.ofDiffeo_comp_mk, ← Hom.mk_comp_ofDiffeo]
    rfl
  obtain ⟨k, -⟩ := hequiv
  have : IsEmpty M₁.carrier := by
    have : ConnectedSpace ((cylinder M₁).carrier ⊕ P.carrier) :=
      k.toHomeomorph.surjective.connectedSpace k.toHomeomorph.continuous
    refine ⟨fun y => ?_⟩
    rcases isClopen_iff.1 (isClopen_range_inl (X := (cylinder M₁).carrier) (Y := P.carrier)) with
      h' | h'
    · exact (h' ▸ mem_range_self ((cylinder M₁).inCollar (Manifold.halfLineMk 0, y)) :
        Sum.inl _ ∈ (∅ : Set ((cylinder M₁).carrier ⊕ P.carrier)))
    · have hr : (Sum.inr pP : (cylinder M₁).carrier ⊕ P.carrier) ∈ range Sum.inl :=
        h' ▸ mem_univ _
      simp at hr
  obtain ⟨e₁, e₂, he₁, he₂, heq⟩ := exists_isGeometric_whiskerLeft (M := M₁) (Hom.mk P : S ⟶ L₀)
  refine ⟨S, L₀, ClosedOrientedManifold.isoOfDiffeo φ hφ ≪≫ e₁, Hom.mk P,
    e₂ ≪≫ ClosedOrientedManifold.isoOfDiffeo ψ hψ, (isGeometric_isoOfDiffeo φ hφ).trans he₁,
    isGenerator_of_isElementaryPiece hP, he₂.trans (isGeometric_isoOfDiffeo ψ hψ), ?_⟩
  rw [hWE, heq]
  simp only [Iso.trans_hom, Category.assoc]
  rfl

/-- **The classification.**  The connected elementary cobordisms are the disc and the pair of
pants, each read in both directions, up to orientation-preserving diffeomorphisms of the ends. -/
theorem isConnectedElementary_iff (f : M ⟶ N) : IsConnectedElementary f ↔
    ∃ (A B : ClosedOrientedManifold 1) (e : M ≅ A) (g : A ⟶ B) (e' : B ≅ N),
      IsGeometric e ∧ IsGenerator g ∧ IsGeometric e' ∧ f = e.hom ≫ g ≫ e'.hom := by
  constructor
  · rintro ⟨W, F, hW, ⟨p, hp, huniq⟩, rfl⟩
    obtain ⟨g, hg, -, -, -, hcrit, -⟩ :=
      F.exists_isMorseOn (τ₀ := 1 / 2) (τ₁ := 1 / 2) (by norm_num) le_rfl (by norm_num)
    refine exists_isGenerator hW hg (p := p) (Set.ext fun x => ?_)
    exact ⟨fun hx => huniq x ((hcrit x).1 hx), fun hx => hx ▸ (hcrit p).2 hp⟩
  · rintro ⟨A, B, _, g, _, ⟨φ, hφ, rfl⟩, hg, ⟨ψ, hψ, rfl⟩, rfl⟩
    obtain ⟨W, F, hW, hF, rfl⟩ := isConnectedElementary_of_isGenerator hg
    refine ⟨(W.relabelOut ψ hψ).relabelIn φ hφ,
      { toFun := F.toFun
        contMDiff_toFun := F.contMDiff_toFun
        preimage_zero := F.preimage_zero.trans (relabelIn_image_inCollar W φ hφ).symm
        preimage_one := F.preimage_one.trans (relabelOut_image_outCollar W ψ hψ).symm
        mem_Icc := F.mem_Icc
        nondegenerate := F.nondegenerate
        isInteriorPoint := F.isInteriorPoint
        injOn := F.injOn }, hW, hF, ?_⟩
    rw [← Hom.ofDiffeo_comp_mk, ← Hom.mk_comp_ofDiffeo]
    rfl

/-! ### Morphisms that are no connected elementary cobordisms -/

/-- The two ends of a connected elementary cobordism are not isomorphic. -/
theorem not_isConnectedElementary_of_iso (e : N ≅ M) (f : M ⟶ N) : ¬ IsConnectedElementary f := by
  rw [isConnectedElementary_iff]
  rintro ⟨A, B, e₁, g, e₂, -, hg, -, -⟩
  have hg' : Hom.IsElementary g := by
    cases hg
    exacts [.pants, .disc, .copants, .cap]
  obtain ⟨Z, hZ⟩ := TQFT.exists_finrank_obj_circle_eq_two
  have hA := TQFT.finrank_obj_ne_zero Z (by rw [hZ]; exact two_ne_zero) A
  have h := hg'.finrank_obj Z
  rw [hZ, TQFT.finrank_obj_eq_of_iso Z (e₂ ≪≫ e ≪≫ e₁)] at h
  omega

/-- The cylinder is no connected elementary cobordism. -/
theorem not_isConnectedElementary_id (M : ClosedOrientedManifold 1) :
    ¬ IsConnectedElementary (𝟙 M) :=
  not_isConnectedElementary_of_iso (Iso.refl M) _

/-- The pair of pants beside the cylinder over a circle has a Morse function with exactly one
critical point, but it is not connected and no connected elementary cobordism. -/
theorem not_isConnectedElementary_pants_sum_cylinder :
    (∃ F : AdaptedMorseFunction (pants.sum (cylinder circle)),
      ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun x) ∧
    ¬ IsConnectedElementary ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) := by
  constructor
  · obtain ⟨F, p, σ, hF, hc, -⟩ :=
      exists_isMorseOn_pants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    obtain ⟨G, hG, hcG⟩ := exists_isMorseOn_cylinder circle (a := 0) (t := 1) one_pos
    have hcrit := criticalSet_sum hF hG
    rw [hc, hcG, image_empty, union_empty, image_singleton] at hcrit
    obtain ⟨H, hH⟩ := (hF.sum hG).exists_adaptedMorseFunction
      (by rw [hcrit]; exact injOn_singleton _ _)
    refine ⟨H, Sum.inl p, ?_, fun y hy => ?_⟩
    · rw [hH]
      exact (hcrit ▸ mem_singleton _ : Sum.inl p ∈ criticalSet (pants.sum (cylinder circle)) _)
    · rw [hH] at hy
      exact (hcrit ▸ (hy : y ∈ criticalSet (pants.sum (cylinder circle)) _) :
        y ∈ ({Sum.inl p} : Set _))
  · intro h
    have hconn : ConnectedSpace (pants.carrier ⊕ (cylinder circle).carrier) :=
      (connectedSpace_and_exists_adaptedMorseFunction (W := pants.sum (cylinder circle)) h).1
    have := connectedSpace_pants
    obtain ⟨x⟩ := (inferInstance : Nonempty pants.carrier)
    rcases isClopen_iff.1
        (isClopen_range_inl (X := pants.carrier) (Y := (cylinder circle).carrier)) with h' | h'
    · exact (h' ▸ mem_range_self x :
        Sum.inl x ∈ (∅ : Set (pants.carrier ⊕ (cylinder circle).carrier)))
    · have hr : (Sum.inr ((cylinder circle).inCollar (Manifold.halfLineMk 0, (1 : Circle))) :
          pants.carrier ⊕ (cylinder circle).carrier) ∈ range Sum.inl := h' ▸ mem_univ _
      simp at hr

end Published2.TwoDimBordism.ConnectedElementarySanity
