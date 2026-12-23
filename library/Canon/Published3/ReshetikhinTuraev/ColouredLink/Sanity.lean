/-
Values and properties of coloured framed links.
-/
import Canon.Published3.ReshetikhinTuraev.ColouredLink
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Dichromatic.CutTrace
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Published2.LinkCombination
import Canon.QuantumInvariant.Dichromatic
import Canon.ReshetikhinTuraev.Refined.Sanity

/-!
# Coloured framed links: values and properties

The evaluation is linear in the colours.  It is the value `Published2.LinkCombination.IsValue` for the
family of the simple objects.  With parts of the Kirby colour it is the graded evaluation
`ReshetikhinTuraev.IsGradedEvaluation`, and with two colours it is the evaluation
`Dichromatic.colourEvaluation` of a closed braid.  The unknot gives the dimensions, the Hopf link
the matrix `S`, and for graded vector spaces a framed knot gives the powers of the twists.

Without a link in it a closed 3-manifold has its invariant `ReshetikhinTuraev.IsStabilisedValue`,
and a framed knot in the 3-sphere has its evaluation.  For vector spaces only the product of the
coefficients remains.  A link in euclidean space has no invariant.
-/

namespace Published3.ReshetikhinTuraev.ColouredLinkSanity

universe w v u

open CategoryTheory MonoidalCategory Limits Metric TensorCat _root_.ReshetikhinTuraev
open _root_.ReshetikhinTuraev.braidClosureValue
open scoped Manifold ContDiff

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- Link. The evaluation is the value `Published2.LinkCombination.IsValue` of a link coloured by linear
combinations of the members of any finite family of objects, for the family of simple objects. -/
theorem isColourEvaluation_iff_isValue [i₀ : Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsRibbon θ) (x : Fin m → SimpleClass C → k)
    (z : k) : IsColourEvaluation k θ L x z ↔
      Published2.LinkCombination.IsValue k θ (fun a : SimpleClass C => a.out) L x z := by
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} (e : Fin m ≃ Component w),
      ∑ col : Component w → SimpleClass C, (∏ i, x i (col (e i))) *
          endScalar k (braidClosureValue.colouredTrace θ (fun a : SimpleClass C => a.out) w col) =
        ∑ c : Fin m → SimpleClass C, (∏ i, x i (c i)) * endScalar k
          (braidClosureValue.colouredTrace θ (fun a : SimpleClass C => a.out) w (c ∘ e.symm)) :=
    fun e => Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ fun col => by
      have h : Equiv.arrowCongr e.symm (Equiv.refl _) col ∘ e.symm = col :=
        funext fun y => congrArg col (e.apply_symm_apply y)
      rw [h]
      rfl
  constructor
  · rintro ⟨n, w, e, i₁, i₂, h, rfl⟩
    obtain rfl : i₁ = i₀ := Subsingleton.elim _ _
    exact ⟨hθ, n, w, e, h, (key e).symm⟩
  · rintro ⟨-, n, w, e, h, rfl⟩
    exact ⟨n, w, Equiv.ofBijective e h.bijective, inferInstance, inferInstance, h,
      key (Equiv.ofBijective e h.bijective)⟩

open Classical in
/-- Link. With the parts of the Kirby colour of prescribed degrees on the components the evaluation
is the graded one. -/
theorem isColourEvaluation_iff_isGradedEvaluation {G : Type*} (deg : SimpleClass C → G)
    (d : Fin m → G) (F : k) :
    IsColourEvaluation k θ L
        (fun i a => if deg a = d i then ribbonScalarDim k θ a.out else 0) F ↔
      IsGradedEvaluation k θ deg L d F := by
  have key {n : ℕ} {w : List (Fin (n - 1) × Bool)} (e : Fin m ≃ Component w)
      [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out]
      (d' : Component w → G) (hd : ∀ i, d' (e i) = d i) :
      ∑ c : Fin m → SimpleClass C,
          (∏ i, if deg (c i) = d i then ribbonScalarDim k θ (c i).out else 0) *
            endScalar k (colouredTrace θ (fun a : SimpleClass C => a.out) w (c ∘ e.symm)) =
        gradedKirbySum k θ (fun a : SimpleClass C => a.out) deg w d' := by
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun c => ?_
    have h1 : (∀ x, deg ((c ∘ e.symm) x) = d' x) ↔ ∀ i, deg (c i) = d i :=
      ⟨fun h i => by simpa [hd] using h (e i), fun h x => by
        obtain ⟨i, rfl⟩ := e.surjective x
        simpa [hd] using h i⟩
    have h2 : ∏ x, ribbonScalarDim k θ ((c ∘ e.symm) x).out = ∏ i, ribbonScalarDim k θ (c i).out :=
      (Fintype.prod_equiv e _ _ fun i => by simp).symm
    change _ = if ∀ x, deg ((c ∘ e.symm) x) = d' x then
      (∏ x, ribbonScalarDim k θ ((c ∘ e.symm) x).out) * _ else 0
    rw [Finset.prod_ite_zero, h2]
    simp only [Finset.mem_univ, true_implies, h1]
    split_ifs
    · rfl
    · rw [zero_mul]
  constructor
  · rintro ⟨n, w, e, i₁, i₂, h, rfl⟩
    exact ⟨n, w, e, d ∘ e.symm, h, fun i => by simp, i₁, i₂, key e _ fun i => by simp⟩
  · rintro ⟨n, w, e, d', h, hd, i₁, i₂, rfl⟩
    exact ⟨n, w, Equiv.ofBijective e h.bijective, i₁, i₂, h,
      (key (Equiv.ofBijective e h.bijective) d' hd).symm⟩

open Classical in
/-- Link. With the colour `X` on the components in `d` and the colour `Y` on the others, the
evaluation `Dichromatic.colourEvaluation` of a closed braid is one of its evaluations as a framed
link. -/
theorem isColourEvaluation_colourEvaluation [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out]
    (V : SimpleClass C ⊕ SimpleClass C → C) (hV : ∀ a, V a = (Sum.elim id id a).out)
    [HasBiproduct V] {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → Component w}
    (h : Braid.IsFramedClosure w L e) (d : Set (Component w)) (X Y : SimpleClass C → k) :
    IsColourEvaluation k θ L (fun i => if e i ∈ d then X else Y)
      (Dichromatic.colourEvaluation k θ V (Sum.elim X Y) w d) := by
  refine ⟨n, w, Equiv.ofBijective e h.bijective, inferInstance, inferInstance, h, ?_⟩
  let e' := Equiv.ofBijective e h.bijective
  let ψ (c : Fin m → SimpleClass C) (x : Component w) : SimpleClass C ⊕ SimpleClass C :=
    if x ∈ d then Sum.inl (c (e'.symm x)) else Sum.inr (c (e'.symm x))
  have hψ (c x) : Sum.elim id id (ψ c x) = c (e'.symm x) := by
    by_cases hx : x ∈ d <;> simp [ψ, hx]
  rw [Dichromatic.colourEvaluation]
  refine (Fintype.sum_of_injective ψ (fun c c' hc => funext fun i => ?_) _ _ (fun col hcol => ?_)
    fun c => ?_).symm
  · simpa [hψ] using congrArg (Sum.elim id id) (congrFun hc (e' i))
  · refine if_neg fun hP => hcol ⟨fun i => Sum.elim id id (col (e' i)), funext fun x => ?_⟩
    have := hP x
    by_cases hx : x ∈ d <;> rcases hcc : col x with a | a <;> simp_all [ψ]
  · rw [if_pos fun x => by by_cases hx : x ∈ d <;> simp [ψ, hx], colouredTrace_eq_cutTrace,
      colouredTrace_eq_cutTrace, cutTrace_congr_retract θ w (fun x => V (ψ c x)) _ _
        (fun x => biproduct.ι_π_self _ _)
        (fun x => eqToHom ((hV _).trans (congrArg _ (hψ c x))) ≫
          biproduct.ι (fun a : SimpleClass C => a.out) (c (e'.symm x)))
        (fun x => biproduct.π (fun a : SimpleClass C => a.out) (c (e'.symm x)) ≫
          eqToHom ((hV _).trans (congrArg _ (hψ c x))).symm) fun x => by simp]
    congr 1
    · refine Fintype.prod_equiv e' _ _ fun i => ?_
      by_cases hx : e i ∈ d <;> simp [ψ, hx, e']
    · exact congrArg _ (congrArg _ (funext fun x => by simp [e']))

/-- Property. Every framed link has an evaluation that is linear in the colour of each component. -/
theorem exists_multilinearMap_isColourEvaluation [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out]
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ F : MultilinearMap k (fun _ : Fin m => SimpleClass C → k) k,
      ∀ x, IsColourEvaluation k θ L x (F x) := by
  obtain ⟨n, w, e, h⟩ := L.exists_isFramedClosure
  let e' := Equiv.ofBijective e h.bijective
  refine ⟨∑ c : Fin m → SimpleClass C,
    endScalar k (colouredTrace θ (fun a : SimpleClass C => a.out) w (c ∘ e'.symm)) •
      (MultilinearMap.mkPiAlgebra k (Fin m) k).compLinearMap fun i => LinearMap.proj (c i),
    fun x => ⟨n, w, e', inferInstance, inferInstance, h, ?_⟩⟩
  simp [mul_comm]

/-- Value. The unknot with the framing zero and the colour `x` has the evaluation
`∑ x a * dim a`. -/
theorem isColourEvaluation_unknot_zero [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsTwist θ) (x : SimpleClass C → k) :
    IsColourEvaluation k θ (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => x) (∑ a, x a * ribbonScalarDim k θ a.out) := by
  refine ⟨1, [], Equiv.ofBijective _ Braid.isFramedClosure_nil_unknot.bijective, inferInstance,
    inferInstance, Braid.isFramedClosure_nil_unknot, ?_⟩
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _).symm _ _ fun a => ?_
  rw [colouredTrace_nil_one θ _ hθ, Fintype.prod_unique]
  rfl

/-- Value. The positive Hopf link with both framings zero and the colours `x`, `y` has the
evaluation `∑ x a * y b * S a b`. -/
theorem isColourEvaluation_hopf [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (x : Fin 2 → SimpleClass C → k) :
    IsColourEvaluation k θ RefinedSanity.hopfLink x
      (∑ a, ∑ b, x 0 a * x 1 b * sMatrix k θ a b) := by
  have h := Braid.isFramedClosure_sq Braid.existsUnique_sameCycle_sq
  refine ⟨2, _, Equiv.ofBijective _ h.bijective, inferInstance, inferInstance, h, ?_⟩
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv _).symm _ _ fun a => ?_
  rw [colouredTrace_hopf, Fin.prod_univ_two]
  have e0 (i : Fin 2) : (Equiv.ofBijective _ h.bijective).symm (Component.mk _ i) = i :=
    (Equiv.ofBijective _ h.bijective).symm_apply_apply i
  simp only [Function.comp_apply, e0]
  rfl

open groupCohomology groupCohomology.mulAbelianCocycles₃ in
/-- Value. For graded vector spaces a framed knot with the colour `x` has exactly one evaluation,
the sum of the coefficients times the twists to the power of the framing. -/
theorem isColourEvaluation_vecG_iff {k : Type u} [Field k] {A : Type v} [CommGroup A] [Fintype A]
    (ζ : mulAbelianCocycles₃ A kˣ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : Fin 1 → SimpleClass (VecG k (toCocycle ζ)) → k) (F : k) :
    IsColourEvaluation k (VecG.twist ζ) L x F ↔
      F = ∑ g : A, x 0 (VecG.simpleClassEquiv k (toCocycle ζ) g) *
        ((ζ.1.2 g g ^ L.framing 0 : kˣ) : k) := by
  have key {n : ℕ} {w : List (Fin (n - 1) × Bool)} (e : Fin 1 ≃ Component w)
      [Fintype (SimpleClass (VecG k (toCocycle ζ)))]
      [HasBiproduct fun a : SimpleClass (VecG k (toCocycle ζ)) => a.out]
      (h : Braid.IsFramedClosure w L e) :
      ∑ c : Fin 1 → SimpleClass (VecG k (toCocycle ζ)), (∏ i, x i (c i)) *
          endScalar k (colouredTrace (VecG.twist ζ)
            (fun a : SimpleClass (VecG k (toCocycle ζ)) => a.out) w (c ∘ e.symm)) =
        ∑ g : A, x 0 (VecG.simpleClassEquiv k (toCocycle ζ) g) *
          ((ζ.1.2 g g ^ L.framing 0 : kˣ) : k) := by
    let _ : Unique (Component w) := e.symm.unique
    refine (Fintype.sum_equiv ((VecG.simpleClassEquiv k (toCocycle ζ)).trans
      (Equiv.funUnique (Fin 1) _).symm) _ _ fun g => ?_).symm
    obtain ⟨f, L₀, -, -, -, hfr⟩ := h
    rw [Fintype.prod_unique, RefinedSanity.colouredTrace_one_component ζ w _ g rfl, hfr 0,
      Subsingleton.elim (e 0) default]
    rfl
  constructor
  · rintro ⟨n, w, e, i₁, i₂, h, rfl⟩
    exact key e h
  · rintro rfl
    obtain ⟨n, w, e, h⟩ := L.exists_isFramedClosure
    let _ : Fintype (SimpleClass (VecG k (toCocycle ζ))) :=
      Fintype.ofEquiv _ (VecG.simpleClassEquiv k (toCocycle ζ))
    exact ⟨n, w, Equiv.ofBijective e h.bijective, inferInstance, inferInstance, h,
      (key (Equiv.ofBijective e h.bijective) h).symm⟩

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {z : k}

/-- Link. Without a link in it a 3-manifold has the invariants
`ReshetikhinTuraev.IsStabilisedValue`, normalised by the two unknots. -/
theorem isColouredLinkValue_zero_iff {K : Knot.Link (𝓡 3) M 0} (TK : Knot.Tube K)
    (x : Fin 0 → SimpleClass C → k) :
    IsColouredLinkValue k θ o TK x z ↔ IsStabilisedValue k θ o z := by
  have key {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (F : k) :
      IsColourEvaluation k θ L (Fin.addCases (n := 0) (fun _ a => ribbonScalarDim k θ a.out) x) F ↔
        IsGradedEvaluation k θ (fun _ => ()) L (fun _ => ()) F := by
    rw [← isColourEvaluation_iff_isGradedEvaluation]
    refine iff_of_eq (congrArg (IsColourEvaluation k θ L · F) (funext fun i => ?_))
    exact (Fin.addCases_left (n := 0) i).trans (funext fun a => (if_pos rfl).symm)
  constructor
  · rintro ⟨m, L, T, g, F, hg, -, -, hF, rfl⟩
    exact ⟨m, L, F, Kirby.SurgeryMeridianSanity.isSurgery_iff_exists_isSurgeryExterior.2
      ⟨inferInstance, _, g, hg⟩, (key L F).1 hF, rfl⟩
  · rintro ⟨m, L, F, hL, hF, rfl⟩
    obtain ⟨-, T, g, hg⟩ := Kirby.SurgeryMeridianSanity.isSurgery_iff_exists_isSurgeryExterior.1 hL
    exact ⟨m, L, T, g, F, hg, fun j => j.elim0, fun j => j.elim0, (key L F).2 hF, rfl⟩

/-- Property. A framed knot in the 3-sphere itself has its evaluations as invariants: the tube `T`
has the framing `a` of the knot as linking number. -/
theorem isColouredLinkValue_sphere {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) (x : Fin 1 → SimpleClass C → k) {F : k}
    (hF : IsColourEvaluation k θ ⟨K, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩ x F) :
    IsColouredLinkValue k θ (Manifold.sphereOrientation 3) T x F := by
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (Kirby.attachingMap (T.sublink (Fin.castAddEmb (n := 0) 1)))
  refine ⟨0, ⟨K, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩, T, id, F,
    ⟨fun i => i.elim0, ⟨h, fun x _ => hh x⟩, contMDiffOn_id,
      fun x _ => Manifold.Orientation.preservesAt_id _ x⟩, fun j => ?_, fun j s w _ => ?_, ?_, ?_⟩
  · obtain rfl := Subsingleton.elim j 0
    rfl
  · obtain rfl := Subsingleton.elim j 0
    rfl
  · convert hF using 1
    refine funext fun i : Fin 1 => ?_
    obtain rfl := Subsingleton.elim i 0
    rfl
  · exact (RefinedSanity.stabilisedEvaluation_empty θ _ F).symm

open groupCohomology groupCohomology.mulAbelianCocycles₃ in
/-- Value. For graded vector spaces a coloured framed knot in the 3-sphere, given by the tube `T`,
has as invariant the sum of the coefficients times the twists to the power of the framing. -/
theorem isColouredLinkValue_vecG_sphere {k : Type u} [Field k] {A : Type v} [CommGroup A]
    [Fintype A] (ζ : mulAbelianCocycles₃ A kˣ)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (x : Fin 1 → SimpleClass (VecG k (toCocycle ζ)) → k) :
    IsColouredLinkValue k (VecG.twist ζ) (Manifold.sphereOrientation 3) T x
      (∑ g : A, x 0 (VecG.simpleClassEquiv k (toCocycle ζ) g) *
        ((ζ.1.2 g g ^ (T.corePair 0).sphereLinkingNumber 0 1 : kˣ) : k)) :=
  isColouredLinkValue_sphere T x ((isColourEvaluation_vecG_iff ζ _ x _).2 rfl)

/-- Value. For vector spaces with the trivial twist a coloured framed link in a 3-manifold has no
invariant but the product of the coefficients of its colours at the one simple object. -/
theorem eq_prod_of_isColouredLinkValue_fgModuleCat {k : Type u} [Field k] {l : ℕ}
    {K : Knot.Link (𝓡 3) M l} {TK : Knot.Tube K}
    {x : Fin l → SimpleClass (FGModuleCat.{u} k) → k} {z : k}
    (h : IsColouredLinkValue k (Iso.refl (𝟭 (FGModuleCat.{u} k))) o TK x z)
    (a : SimpleClass (FGModuleCat.{u} k)) : z = ∏ j, x j a := by
  have := fgModuleCatSimpleClassUnique k
  obtain ⟨m, L, T, g, F, -, -, -, ⟨n, w, e, i₁, i₂, -, rfl⟩, rfl⟩ := h
  have hX := fgModuleCat_finrank_biproduct_simpleClass k
  rw [stabilisedEvaluation, fgModuleCat_gaussSum_refl, fgModuleCat_gaussSum_refl, one_pow, one_pow,
    mul_one, div_one, Fintype.sum_eq_single (fun _ => a) fun c _ =>
      absurd (Subsingleton.elim c _) ‹_›,
    colouredTrace_of_unique_of_braiding_eq_id _ _ (fgModuleCat_braiding_eq_id k _ hX),
    fgModuleCat_endScalar_ribbonDim_refl, fgModuleCat_finrank_tensorPow, hX, one_pow,
    Nat.cast_one, mul_one, Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [Finset.prod_eq_one fun i _ => ?_, one_mul]
  rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl, fgModuleCat_finrank_simpleClass_out,
    Nat.cast_one]

/-- Property. A framed link in euclidean space has no invariant: the manifold is not closed. -/
theorem not_isColouredLinkValue_euclideanSpace {l : ℕ}
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} (TK : Knot.Tube K)
    (x : Fin l → SimpleClass C → k) : ¬ IsColouredLinkValue k θ o TK x z := by
  rintro ⟨m, L, T, g, F, hg, -⟩
  exact Kirby.SurgeryMeridianSanity.not_isSurgeryExterior_euclideanSpace _ _ o g hg

end Manifold

end Published3.ReshetikhinTuraev.ColouredLinkSanity
