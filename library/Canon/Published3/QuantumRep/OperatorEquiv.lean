/-
The isomorphism of operator spaces induced by a diffeomorphism of coloured marked surfaces.
-/
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.QuantumRep.RadicalIdeal
import Canon.Lemmas.Skein.Functoriality

/-!
# Diffeomorphisms of coloured surfaces and curve operators

Let `Φ : S → S'` be an orientation-preserving diffeomorphism of oriented surfaces with marked
points.  It moves the framed links of the thickened punctured surface by `Φ × id`, which keeps the
heights.  When `Φ` carries the marked points of `S` onto those of `S'` and keeps the colours of the
marked points and of the boundary components, it carries the relations of the operator space of `S`
to those of the operator space of `S'`, so the two operator spaces are isomorphic.

## Main definition

* `Published3.QuantumRep.operatorEquiv`: the isomorphism `[L] ↦ [(Φ × id)(L)]`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.QuantumRep

open _root_.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  {P : Set S} {P' : Set S'}

/-- A diffeomorphism that carries `P` onto `P'` carries the closure of `P` onto that of `P'`. -/
theorem image_closure_eq (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hP : Φ '' P = P') :
    Φ '' closure P = closure P' :=
  (Φ.toHomeomorph.image_closure P).trans (congrArg closure hP)

/-- The restriction of a diffeomorphism that carries the marked points `P` onto `P'` to the points
outside the closures of `P` and `P'`. -/
def puncturedEquiv (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hP : Φ '' P = P') :
    punctured P ≃ₘ^∞⟮I, I'⟯ punctured P' where
  toEquiv := Φ.toEquiv.subtypeEquiv fun x => by
    rw [mem_punctured, mem_punctured, ← image_closure_eq Φ hP, not_iff_not]
    exact Φ.injective.mem_set_image.symm
  contMDiff_toFun := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact Φ.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact Φ.symm.contMDiff.comp contMDiff_subtype_val

/-- The diffeomorphism `Φ × id` of the thickened punctured surfaces. -/
def thickenedEquiv (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hP : Φ '' P = P') :
    (punctured P × ℝ) ≃ₘ^∞⟮I.prod 𝓘(ℝ, ℝ), I'.prod 𝓘(ℝ, ℝ)⟯ (punctured P' × ℝ) :=
  (puncturedEquiv Φ hP).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)

variable [IsManifold I ∞ S] [IsManifold I' ∞ S'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {A : ℂˣ}

/-- The diffeomorphism `Φ × id` preserves the product orientations when `Φ` preserves the
orientations of the surfaces. -/
theorem preserves_thickenedEquiv (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hΦ : o.Preserves o' Φ)
    (hP : Φ '' P = P') :
    (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
      (Skein.thickenedOrientation (o'.restrictOpens (punctured P'))) (thickenedEquiv Φ hP) :=
  Manifold.Orientation.Preserves.prodMap
    (Manifold.Orientation.preserves_restrictOpens_of_comp (j := Φ) (fun _ => rfl)
      (fun v => (puncturedEquiv Φ hP).contMDiff.mdifferentiableAt (by simp))
      (fun x _ => Φ.contMDiff.mdifferentiableAt (by simp)) fun x _ => hΦ x)
    (Manifold.Orientation.Preserves.id Manifold3.realLine)
    ((puncturedEquiv Φ hP).contMDiff.mdifferentiable (by simp)) mdifferentiable_id

variable [T2Space S'] {c : ConnectedComponents (I.boundary S) → ℕ} {d : S → ℕ}
  {c' : ConnectedComponents (I'.boundary S') → ℕ} {d' : S' → ℕ}

/-- The homomorphism of skein modules induced by `Φ × id` maps the relations of the operator space
of `S` to relations of the operator space of `S'`, when `Φ` keeps the marked points and the
colours. -/
theorem map_relations_le (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hΦ : o.Preserves o' Φ) (hP : Φ '' P = P')
    (hc : ∀ (x : I.boundary S) (y : I'.boundary S'), Φ x = y →
      c' (ConnectedComponents.mk y) = c (ConnectedComponents.mk x))
    (hd : ∀ p ∈ P, d' (Φ p) = d p) :
    (relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d).map
        (Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
          (Skein.thickenedOrientation (o'.restrictOpens (punctured P'))) ℂ A (thickenedEquiv Φ hP)) ≤
      relations (Skein.thickenedOrientation (o'.restrictOpens (punctured P'))) A c' d' := by
  set Ψ := thickenedEquiv Φ hP
  have hΨ := preserves_thickenedEquiv Φ hΦ hP
  have hinj : Function.Injective (Prod.map Φ (id : ℝ → ℝ)) :=
    Φ.injective.prodMap Function.injective_id
  -- images of framed links
  have hmk (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :=
    Skein.SkeinModule.map_mk (R := ℂ) (A := A) Ψ.contMDiff Ψ.injective hΨ L
  have hsh (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
      shadow (L.map Ψ : Skein.FramedLink (I'.prod 𝓘(ℝ, ℝ)) (punctured P' × ℝ)) =
        Prod.map Φ id '' shadow L := by
    rw [shadow, Skein.FramedLink.coe_map Ψ.contMDiff Ψ.injective hΨ, shadow, Set.image_image,
      Set.image_image]
    rfl
  have hprod (X : Set S) (J : Set ℝ) : Prod.map Φ id '' (X ×ˢ J) = (Φ '' X) ×ˢ J := by
    rw [Set.prodMap_image_prod, Set.image_id]
  rw [relations, Submodule.map_sup]
  refine sup_le (le_trans ?_ le_sup_left) (le_trans ?_ le_sup_right)
  · rintro _ ⟨x, hx, rfl⟩
    exact map_mem_radical Ψ.contMDiff Ψ.injective hΨ hx
  · rw [Submodule.map_span_le]
    rintro _ (⟨L, L', e, hp, hec, hei, heP, hdisj, hL', rfl⟩ |
      ⟨L, L', e, b, hec, hei, heb, heP, hdisj, hL', rfl⟩)
    · refine Submodule.subset_span (Or.inl ⟨L.map Ψ, L'.map Ψ, Φ ∘ e, ?_,
        Φ.continuous.comp_continuousOn hec, Φ.injective.comp_injOn hei, ?_, ?_, ?_, ?_⟩)
      · rw [← hP]
        exact Set.mem_image_of_mem Φ hp
      · rw [Set.image_comp, ← image_closure_eq Φ hP, ← Set.image_inter (f := Φ) Φ.injective, heP,
          Set.image_singleton, Function.comp_apply]
      · rw [hsh, Set.image_comp, ← hprod]
        exact (Set.disjoint_image_iff hinj).2 hdisj
      · rw [hsh, hsh, hL', Set.image_union, hprod, Set.image_comp]
      · rw [map_sub, map_smul, hmk, hmk, Function.comp_apply, hd _ hp]
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe b
      have hb : Φ '' I.boundary S = I'.boundary S' := Φ.image_boundary (by simp)
      have hx : Φ x ∈ I'.boundary S' := hb ▸ Set.mem_image_of_mem Φ x.2
      refine Submodule.subset_span (Or.inr ⟨L.map Ψ, L'.map Ψ, Φ ∘ e, ConnectedComponents.mk ⟨Φ x, hx⟩,
        Φ.continuous.comp_continuousOn hec, Φ.injective.comp_injOn hei, ?_, ?_, ?_, ?_, ?_⟩)
      · rw [connectedComponents_preimage_singleton] at heb ⊢
        rw [← connectedComponentIn_eq_image x.2] at heb
        rw [← connectedComponentIn_eq_image hx, Set.image_comp, heb, ← hb]
        exact Φ.toHomeomorph.image_connectedComponentIn x.2
      · rw [Set.image_comp, ← image_closure_eq Φ hP]
        exact (Set.disjoint_image_iff Φ.injective).2 heP
      · rw [hsh, Set.image_comp, ← hprod]
        exact (Set.disjoint_image_iff hinj).2 hdisj
      · rw [hsh, hsh, hL', Set.image_union, hprod, Set.image_comp]
      · rw [map_sub, map_smul, hmk, hmk]
        rw [hc x ⟨Φ x, hx⟩ rfl]

/-- The **isomorphism of operator spaces induced by a diffeomorphism** of coloured marked surfaces.
Let `Φ : S → S'` be a diffeomorphism that preserves the orientations, carries the marked points `P`
of `S` onto the marked points `P'` of `S'`, and keeps the colours of the marked points and of the
boundary components. The isomorphism sends the class of a framed link `L` of the thickened punctured
surface `(S ∖ P) × ℝ` to the class of its image under `Φ × id`. Since `Φ × id` keeps the heights,
stacks of links go to stacks, which is the composition of operators.

See more: przytycki-fundamentals-kbsm p.5
See more: freedman-walker-wang p.10
Convention: the map that `Φ × id` induces on skein modules, passed to the quotients which stand for the operators of the theory, `C ↦ V_Φ C V_Φ⁻¹`; for `S = S'` this is the action of `Φ`. -/
def operatorEquiv [T2Space S] (A : ℂˣ) (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hΦ : o.Preserves o' Φ)
    (hP : Φ '' P = P')
    (hc : ∀ (x : I.boundary S) (y : I'.boundary S'), Φ x = y →
      c' (ConnectedComponents.mk y) = c (ConnectedComponents.mk x))
    (hd : ∀ p ∈ P, d' (Φ p) = d p) :
    OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o' P' A c' d' :=
  Submodule.Quotient.equiv _ _
    (Skein.SkeinModule.mapEquiv (thickenedEquiv Φ hP) (preserves_thickenedEquiv Φ hΦ hP)) <|
      le_antisymm (map_relations_le Φ hΦ hP hc hd) fun y hy => by
        have hP' : Φ.symm '' P' = P := by
          rw [← hP, Set.image_image]
          simp
        refine ⟨(Skein.SkeinModule.mapEquiv (thickenedEquiv Φ hP)
          (preserves_thickenedEquiv Φ hΦ hP)).symm y, ?_, LinearEquiv.apply_symm_apply _ y⟩
        refine map_relations_le Φ.symm hΦ.diffeomorph_symm hP' (fun x y h => ?_) (fun p hp => ?_)
          (Submodule.mem_map_of_mem hy)
        · exact (hc y x (by rw [← h, Φ.apply_symm_apply])).symm
        · obtain ⟨q, hq, rfl⟩ : p ∈ Φ '' P := hP ▸ hp
          rw [Φ.symm_apply_apply, hd q hq]

end Published3.QuantumRep
