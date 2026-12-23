import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.TwistFunctional
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Published3.QuantumRep.OperatorEquiv

/-!
# Tests for the isomorphism of operator spaces induced by a diffeomorphism

The isomorphism moves the classes of framed links by `Φ × id`, which determines it. The identity
induces the identity, composites induce composites, and products of operators, where they are given
by stacking links, are preserved. For a diffeomorphism of one surface the isomorphism is the quantum
representation of its mapping class; so the Dehn twist of the torus induces an isomorphism other
than the identity.
-/

namespace Published3.QuantumRep

open scoped Manifold ContDiff
open _root_.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] [T2Space S']
  {P : Set S} {P' : Set S'} {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {A : ℂˣ}
  {c : ConnectedComponents (I.boundary S) → ℕ} {d : S → ℕ}
  {c' : ConnectedComponents (I'.boundary S') → ℕ} {d' : S' → ℕ}

/-- The class of a framed link goes to the class of its image under `Φ × id`. -/
theorem operatorEquiv_mk (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hΦ : o.Preserves o' Φ) (hP : Φ '' P = P')
    (hc : ∀ (x : I.boundary S) (y : I'.boundary S'), Φ x = y →
      c' (ConnectedComponents.mk y) = c (ConnectedComponents.mk x))
    (hd : ∀ p ∈ P, d' (Φ p) = d p)
    {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    {L' : Skein.FramedLink (I'.prod 𝓘(ℝ, ℝ)) (punctured P' × ℝ)}
    (h : shadow L' = Prod.map Φ id '' shadow L) :
    operatorEquiv A Φ hΦ hP hc hd (OperatorSpace.mk o P A c d L) =
      OperatorSpace.mk o' P' A c' d' L' := by
  have h' : (L' : Set (punctured P' × ℝ)) = thickenedEquiv Φ hP '' (L : Set (punctured P × ℝ)) := by
    refine (Subtype.val_injective.prodMap Function.injective_id).image_injective (h.trans ?_)
    rw [shadow, Set.image_image, Set.image_image]
    rfl
  exact congrArg Submodule.Quotient.mk (Skein.SkeinModule.map_mk_of_coe_eq
    (thickenedEquiv Φ hP).contMDiff (thickenedEquiv Φ hP).injective
    (preserves_thickenedEquiv Φ hΦ hP) h')

omit [T2Space S] in
/-- Every framed link has an image under `Φ × id`. -/
theorem exists_shadow_eq (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hΦ : o.Preserves o' Φ) (hP : Φ '' P = P')
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    ∃ L' : Skein.FramedLink (I'.prod 𝓘(ℝ, ℝ)) (punctured P' × ℝ),
      shadow L' = Prod.map Φ id '' shadow L := by
  refine ⟨L.map (thickenedEquiv Φ hP), ?_⟩
  rw [shadow, Skein.FramedLink.coe_map (thickenedEquiv Φ hP).contMDiff
    (thickenedEquiv Φ hP).injective (preserves_thickenedEquiv Φ hΦ hP), shadow, Set.image_image,
    Set.image_image]
  rfl

/-- The isomorphism is the only linear map with these values on the classes of framed links. -/
theorem eq_operatorEquiv (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hΦ : o.Preserves o' Φ) (hP : Φ '' P = P')
    (hc : ∀ (x : I.boundary S) (y : I'.boundary S'), Φ x = y →
      c' (ConnectedComponents.mk y) = c (ConnectedComponents.mk x))
    (hd : ∀ p ∈ P, d' (Φ p) = d p)
    (T : OperatorSpace o P A c d →ₗ[ℂ] OperatorSpace o' P' A c' d')
    (hT : ∀ (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ))
      (L' : Skein.FramedLink (I'.prod 𝓘(ℝ, ℝ)) (punctured P' × ℝ)),
      shadow L' = Prod.map Φ id '' shadow L →
        T (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o' P' A c' d' L') :
    T = operatorEquiv A Φ hΦ hP hc hd := by
  refine LinearMap.ext_on_range (span_range_operatorSpace_mk o P A c d) fun L => ?_
  obtain ⟨L', hL'⟩ := exists_shadow_eq Φ hΦ hP L
  exact (hT L L' hL').trans (operatorEquiv_mk Φ hΦ hP hc hd hL').symm

/-- The isomorphism induced by a composite is the composite of the isomorphisms. -/
theorem operatorEquiv_trans {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {S'' : Type*} [TopologicalSpace S''] [ChartedSpace H'' S''] [IsManifold I'' ∞ S''] [T2Space S'']
    {P'' : Set S''} {o'' : Manifold.Orientation I'' S''}
    {c'' : ConnectedComponents (I''.boundary S'') → ℕ} {d'' : S'' → ℕ}
    (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hΦ : o.Preserves o' Φ) (hP : Φ '' P = P')
    (hc : ∀ (x : I.boundary S) (y : I'.boundary S'), Φ x = y →
      c' (ConnectedComponents.mk y) = c (ConnectedComponents.mk x))
    (hd : ∀ p ∈ P, d' (Φ p) = d p)
    (Ψ : S' ≃ₘ^∞⟮I', I''⟯ S'') (hΨ : o'.Preserves o'' Ψ) (hP' : Ψ '' P' = P'')
    (hc' : ∀ (x : I'.boundary S') (y : I''.boundary S''), Ψ x = y →
      c'' (ConnectedComponents.mk y) = c' (ConnectedComponents.mk x))
    (hd' : ∀ p ∈ P', d'' (Ψ p) = d' p) (h₁ h₂ h₃ h₄) :
    operatorEquiv (o := o) (o' := o'') (P := P) (P' := P'') (c := c) (c' := c'') (d := d) (d' := d'') A
        (Φ.trans Ψ) h₁ h₂ h₃ h₄ =
      (operatorEquiv A Φ hΦ hP hc hd).trans (operatorEquiv A Ψ hΨ hP' hc' hd') := by
  refine LinearEquiv.toLinearMap_injective
    (LinearMap.ext_on_range (span_range_operatorSpace_mk o P A c d) fun L => ?_)
  obtain ⟨L', hL'⟩ := exists_shadow_eq Φ hΦ hP L
  obtain ⟨L'', hL''⟩ := exists_shadow_eq Ψ hΨ hP' L'
  refine (operatorEquiv_mk _ _ _ _ _ (L' := L'') ?_).trans ?_
  · rw [hL'', hL', Set.image_image]
    rfl
  · exact ((congrArg (operatorEquiv A Ψ hΨ hP' hc' hd') (operatorEquiv_mk Φ hΦ hP hc hd hL')).trans
      (operatorEquiv_mk Ψ hΨ hP' hc' hd' hL'')).symm

/-- The identity of a surface induces the identity. -/
theorem operatorEquiv_refl :
    operatorEquiv A (Diffeomorph.refl I S ∞) (Manifold.Orientation.Preserves.id o) (Set.image_id P)
      (fun x y h => by rw [Subtype.ext h.symm]) (fun p _ => rfl) =
        LinearEquiv.refl ℂ (OperatorSpace o P A c d) := by
  refine linearEquiv_operatorSpace_ext fun L => operatorEquiv_mk _ _ _ _ _ ?_
  exact (Set.image_id (shadow L)).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- The stack of two framed links, read in `S × ℝ`. -/
theorem shadow_stack (L₁ L₂ : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    shadow (L₁.stack L₂) = Prod.map id Skein.Height.up '' shadow L₁ ∪
      Prod.map id Skein.Height.down '' shadow L₂ := by
  rw [shadow, Skein.FramedLink.coe_stack, Set.image_union, shadow, shadow, Set.image_image,
    Set.image_image, Set.image_image, Set.image_image]
  rfl

/-- Products of operators are preserved.  If the products of two operator spaces are given on the
classes of framed links by stacking the first link above the second, then the isomorphism is
multiplicative. -/
theorem operatorEquiv_mul (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hΦ : o.Preserves o' Φ) (hP : Φ '' P = P')
    (hc : ∀ (x : I.boundary S) (y : I'.boundary S'), Φ x = y →
      c' (ConnectedComponents.mk y) = c (ConnectedComponents.mk x))
    (hd : ∀ p ∈ P, d' (Φ p) = d p)
    (μ : OperatorSpace o P A c d →ₗ[ℂ] OperatorSpace o P A c d →ₗ[ℂ] OperatorSpace o P A c d)
    (hμ : ∀ L₁ L₂, μ (OperatorSpace.mk o P A c d L₁) (OperatorSpace.mk o P A c d L₂) =
      OperatorSpace.mk o P A c d (L₁.stack L₂))
    (μ' : OperatorSpace o' P' A c' d' →ₗ[ℂ] OperatorSpace o' P' A c' d' →ₗ[ℂ]
      OperatorSpace o' P' A c' d')
    (hμ' : ∀ L₁ L₂, μ' (OperatorSpace.mk o' P' A c' d' L₁) (OperatorSpace.mk o' P' A c' d' L₂) =
      OperatorSpace.mk o' P' A c' d' (L₁.stack L₂))
    (x y : OperatorSpace o P A c d) :
    operatorEquiv A Φ hΦ hP hc hd (μ x y) =
      μ' (operatorEquiv A Φ hΦ hP hc hd x) (operatorEquiv A Φ hΦ hP hc hd y) := by
  let T := (operatorEquiv A Φ hΦ hP hc hd).toLinearMap
  suffices h : μ.compr₂ T = μ'.compl₁₂ T T from LinearMap.congr_fun₂ h x y
  refine LinearMap.ext_on_range (span_range_operatorSpace_mk o P A c d) fun L₁ =>
    LinearMap.ext_on_range (span_range_operatorSpace_mk o P A c d) fun L₂ => ?_
  obtain ⟨L₁', h₁⟩ := exists_shadow_eq Φ hΦ hP L₁
  obtain ⟨L₂', h₂⟩ := exists_shadow_eq Φ hΦ hP L₂
  change operatorEquiv A Φ hΦ hP hc hd (μ (OperatorSpace.mk o P A c d L₁) (OperatorSpace.mk o P A c d L₂)) =
    μ' (operatorEquiv A Φ hΦ hP hc hd (OperatorSpace.mk o P A c d L₁))
      (operatorEquiv A Φ hΦ hP hc hd (OperatorSpace.mk o P A c d L₂))
  rw [hμ, operatorEquiv_mk Φ hΦ hP hc hd h₁, operatorEquiv_mk Φ hΦ hP hc hd h₂, hμ']
  refine operatorEquiv_mk Φ hΦ hP hc hd ?_
  rw [shadow_stack, shadow_stack, h₁, h₂, Set.image_union, Set.image_image, Set.image_image,
    Set.image_image, Set.image_image]
  rfl

/-- **The quantum representation.**  For a diffeomorphism `f` of one marked surface the isomorphism
is the action of the mapping class of `f`. -/
theorem operatorEquiv_eq_rep (f : Surface.diffeoGroup o P)
    (hf : ∀ g : Surface.diffeoGroup o P, (QuotientGroup.mk g : Surface.Mod o P) = QuotientGroup.mk f →
      ∀ p ∈ P, d ((g : S ≃ₜ S) p) = d p) :
    operatorEquiv A ⟨(f : S ≃ₜ S).toEquiv, Surface.contMDiff_of_mem_diffeoGroup f.2,
        Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩ f.2.1.1.2.2 f.2.2
      (fun x y h => by rw [Subtype.ext (h.symm.trans (f.2.1.2 x x.2))]) (hf f rfl) =
        rep o P A c d (QuotientGroup.mk f) hf := by
  refine linearEquiv_operatorSpace_ext fun L => ?_
  obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
  rw [rep_mk_of_shadow hf f rfl hL']
  exact operatorEquiv_mk _ _ _ _ _ hL'

/-- The identity of the torus induces the identity. -/
theorem operatorEquiv_refl_torus (A : ℂˣ) :
    operatorEquiv (c := 0) (c' := 0) (d := 0) (d' := 0) A
      (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞)
      (Manifold.Orientation.Preserves.id Surface.torusOrientation) (Set.image_id ∅)
      (fun _ _ _ => rfl) (fun _ _ => rfl) = LinearEquiv.refl ℂ _ :=
  operatorEquiv_refl

/-- The Dehn twist `(z, w) ↦ (z * w, w)` of the torus induces an automorphism other than the
identity when `A ^ 12 = 1` and `A ^ 3 ≠ -1`. -/
theorem operatorEquiv_twist_ne_refl {A : ℂˣ} (hA : A ^ 12 = 1) (hA3 : (A : ℂ) ^ 3 ≠ -1)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) :
    operatorEquiv (c := 0) (c' := 0) (d := 0) (d' := 0) A
      ⟨(f : Circle × Circle ≃ₜ Circle × Circle).toEquiv, Surface.contMDiff_of_mem_diffeoGroup f.2,
        Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩ f.2.1.1.2.2 f.2.2 (fun _ _ _ => rfl)
      (fun _ _ => rfl) ≠ LinearEquiv.refl ℂ _ := by
  have e : f = Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation x).symm)
  refine fun h => rep_torus_twist_ne_one_of_linkingValue hA hA3 0 0 (Skein.linkingFunctional ℂ A hA)
    (Skein.linkingFunctional_mk ℂ A hA) ?_
  rw [← e]
  exact (operatorEquiv_eq_rep f fun _ _ _ _ => rfl).symm.trans h

end Published3.QuantumRep
