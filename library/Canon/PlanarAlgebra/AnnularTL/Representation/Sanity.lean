import Canon.PlanarAlgebra.AnnularTL.Representation
import Canon.PlanarAlgebra.AnnularTL.Witnesses.Turnbacks
import Canon.PlanarAlgebra.AnnularTL.Witnesses.Constant
import Canon.PlanarAlgebra.AnnularTL.Witnesses.Cyclic
import Canon.PlanarAlgebra.AnnularTL.Witnesses.Positive
import Canon.PlanarAlgebra.AnnularTL.Diagram.Sanity
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.Representation
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Util.TermReduce
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Unshaded
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.NextWeight

/-!
# Tests of Hilbert representations

At loop value one every diagram may act as the identity of a fixed Hilbert space. The resulting
representation is irreducible for a line and not for a plane; it has lowest weight zero. At other
loop values it does not exist, because a circle that bounds a disc counts `δ`; the representation
by three colours has loop value three and contains the Temperley–Lieb planar algebra, shaded or
not, as a module. The tangles `F_i` have ranges of one dimension for all `i`, of dimension one just
above a lowest weight for loop values above two. The finite-dimensional representations are the
Hilbert modules of Jones.
-/

namespace AnnularTL.RepresentationSanity

universe u

open DiagramSanity Witnesses
open scoped InnerProductSpace

/-- The unshaded category has the trivial representation too. -/
theorem exists_unshadedRep :
    ∃ V : UnshadedRep.{0} 1, ∀ m, Nontrivial (V.space m) :=
  ⟨constRep _ _ ℂ, fun _ => (inferInstance : Nontrivial ℂ)⟩

/-- The shaded category has the zero representation at every real loop value. -/
theorem nonempty_shadedRep : ∀ δ : ℝ, Nonempty (ShadedRep.{0} δ) := fun δ =>
  ⟨{ space := fun _ => EuclideanSpace ℂ (Fin 0)
     map := fun _ => 0
     map_eq_of_looselyEquivalent := fun _ _ _ => rfl
     map_id := fun _ _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
     map_comp := fun _ _ _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
     inner_map := fun _ _ _ _ => by simp }⟩

/-- So has the unshaded one. -/
theorem nonempty_unshadedRep : ∀ δ : ℝ, Nonempty (UnshadedRep.{0} δ) := fun δ =>
  ⟨{ space := fun _ => EuclideanSpace ℂ (Fin 0)
     map := fun _ => 0
     map_eq_of_looselyEquivalent := fun _ _ _ => rfl
     map_id := fun _ _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
     map_comp := fun _ _ _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
     inner_map := fun _ _ _ _ => by simp }⟩

/-- The trivial representation on the line is irreducible. -/
theorem isIrreducible_lineRep : lineRep.IsIrreducible := by
  refine ⟨⟨.empty false, (inferInstance : Nontrivial ℂ)⟩, fun W hW => ?_⟩
  by_cases h : ∀ x, W x = ⊥
  · exact Or.inl h
  · obtain ⟨x, hx⟩ := not_forall.1 h
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
    refine Or.inr fun y => Submodule.eq_top_iff'.2 fun (w : ℂ) => ?_
    obtain ⟨D⟩ := exists_shadedDiagram x y
    let c : ℂ := v
    have h' : (c : lineRep.space y) ∈ W y := hW.2 x y D v hv
    have h'' := (W y).smul_mem (w / c) h'
    have e : (w / c) • (c : ℂ) = w := div_mul_cancel₀ w hv0
    exact e ▸ h''


/-- The trivial representation on a plane is not irreducible. -/
theorem not_isIrreducible_planeRep : ¬ planeRep.IsIrreducible := by
  intro h
  let v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  rcases h.2 (fun _ => Submodule.span ℂ {v})
    ⟨fun _ => (ℂ ∙ v).closed_of_finiteDimensional, fun _ _ _ w hw => hw⟩ with h' | h'
  · have h'' : (v : EuclideanSpace ℂ (Fin 2)) = 0 :=
      Submodule.span_singleton_eq_bot.1 (h' (.empty false))
    simp [v] at h''
  · have := (h' (.empty false)).ge (Submodule.mem_top (x := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    have hc' : c • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2)) =
        EuclideanSpace.single 1 1 := hc
    have := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 1) hc'
    simp at this

/-- An irreducible representation may live at both empty boundaries: irreducibility needs only
the diagrams between different objects to connect them. -/
theorem exists_irreducible_spread :
    ∃ V : ShadedRep.{0} 1, V.IsIrreducible ∧ (∃ v : V.space (.empty false), v ≠ 0) ∧
      ∃ w : V.space (.empty true), w ≠ 0 :=
  ⟨lineRep, isIrreducible_lineRep, ⟨show lineRep.space _ from (1 : ℂ), one_ne_zero (α := ℂ)⟩,
    ⟨show lineRep.space _ from (1 : ℂ), one_ne_zero (α := ℂ)⟩⟩

/-- A representation all of whose spaces are zero is not irreducible. -/
theorem not_isIrreducible_zero :
    ¬ (constRep ShadedObj.size (fun x y D => D.IsShaded x y) PUnit.{1}).IsIrreducible := by
  rintro ⟨⟨x, hx⟩, -⟩
  exact not_nontrivial PUnit hx

/-- The trivial representation on the line is finite-dimensional, that on `ℓ²` is not. -/
theorem isFiniteDimensional_values :
    lineRep.IsFiniteDimensional ∧
      ¬ (constRep ShadedObj.size (fun x y D => D.IsShaded x y)
        (lp (fun _ : ℕ => ℂ) 2)).IsFiniteDimensional := by
  refine ⟨fun _ => (inferInstance : FiniteDimensional ℂ ℂ), fun h => ?_⟩
  have : FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := h (.empty false)
  have hli : LinearIndependent ℂ (fun i : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ)) := by
    refine (orthonormal_iff_ite.2 fun i j => ?_ : Orthonormal ℂ
      (fun i : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ))).linearIndependent
    rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
    split <;> simp
  exact @not_finite ℕ inferInstance hli.finite

/-- Separable spaces need not be finite-dimensional: `ℓ²` at every level. -/
theorem exists_separable_not_isFiniteDimensional :
    ∃ V : UnshadedRep.{0} 1, (∀ m, TopologicalSpace.SeparableSpace (V.space m)) ∧
      ¬ V.IsFiniteDimensional := by
  refine ⟨constRep _ _ (lp (fun _ : ℕ => ℂ) 2), fun _ => ?_, fun h => ?_⟩
  · change TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℂ) 2)
    rw [← TopologicalSpace.isSeparable_univ_iff]
    refine (((Set.countable_range (fun i : ℕ =>
      lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ))).isSeparable.span (R := ℂ)).closure).mono
        fun v _ => ?_
    refine mem_closure_of_tendsto (lp.hasSum_single (by simp) v).tendsto_sum_nat
      (Filter.Eventually.of_forall fun n => Submodule.sum_mem _ fun i _ => ?_)
    have e : lp.single (E := fun _ : ℕ => ℂ) 2 i (v i) =
        v i • lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ) := by
      rw [← lp.single_smul]; simp
    exact e ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have : FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := h 0
    have hli : LinearIndependent ℂ (fun i : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ)) := by
      refine (orthonormal_iff_ite.2 fun i j => ?_ : Orthonormal ℂ
        (fun i : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ))).linearIndependent
      rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
      split <;> simp
    exact @not_finite ℕ inferInstance hli.finite

/-- Jones's definition: linear maps for the annular diagrams between finite-dimensional Hilbert
spaces, with the laws of a module and with the reflected diagram as the adjoint, are the same as a
finite-dimensional representation. -/
theorem jonesModule_iff {δ : ℝ} (H : ShadedObj → Type u) [∀ x, NormedAddCommGroup (H x)]
    [∀ x, InnerProductSpace ℂ (H x)] [∀ x, FiniteDimensional ℂ (H x)]
    (a : ∀ x y, ShadedDiagram x y → H x →ₗ[ℂ] H y) :
    ((∀ x y (D D' : ShadedDiagram x y), D.1.LooselyEquivalent D'.1 → a x y D = a x y D') ∧
      (∀ x, a x x ⟨Diagram.id x.size, Diagram.isShaded_id x⟩ = LinearMap.id) ∧
      (∀ x y z (E : ShadedDiagram y z) (D : ShadedDiagram x y), a y z E ∘ₗ a x y D =
        (δ : ℂ) ^ E.1.circles D.1 • a x z ⟨E.1.comp D.1, E.2.comp D.2⟩) ∧
      ∀ x y (D : ShadedDiagram x y) (v : H x) (w : H y),
        inner ℂ (a x y D v) w = inner ℂ v (a y x ⟨D.1.adjoint, D.2.adjoint⟩ w)) ↔
    ∃ V : ShadedRep.{u} δ, V.IsFiniteDimensional ∧ ∃ e : ∀ x, V.space x ≃ₗᵢ[ℂ] H x,
      ∀ x y (D : ShadedDiagram x y) (v : V.space x), e y (V.map D v) = a x y D (e x v) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hc : ∀ x, CompleteSpace (H x) := fun x => FiniteDimensional.complete ℂ (H x)
    refine ⟨{ space := H
              map := fun {x y} D => (a x y D).toContinuousLinearMap
              map_eq_of_looselyEquivalent := fun D D' h => by rw [h1 _ _ D D' h]
              map_id := fun x h => ContinuousLinearMap.ext fun v => LinearMap.congr_fun (h2 x) v
              map_comp := fun E D h => ContinuousLinearMap.ext fun v =>
                LinearMap.congr_fun (h3 _ _ _ E D) v
              inner_map := fun D h v w => h4 _ _ D v w }, fun _ => inferInstance,
      fun x => LinearIsometryEquiv.refl ℂ (H x), fun _ _ _ _ => rfl⟩
  · rintro ⟨V, -, e, he⟩
    have ha : ∀ x y D (v : H x), a x y D v = e y (V.map D ((e x).symm v)) := fun x y D v => by
      rw [he, LinearIsometryEquiv.apply_symm_apply]
    refine ⟨fun x y D D' h => LinearMap.ext fun v => ?_, fun x => LinearMap.ext fun v => ?_,
      fun x y z E D => LinearMap.ext fun v => ?_, fun x y D v w => ?_⟩
    · rw [ha, ha, V.map_eq_of_looselyEquivalent D D' h]
    · rw [ha, V.map_id]
      exact (e x).apply_symm_apply v
    · have := DFunLike.congr_fun (V.map_comp E D (E.2.comp D.2)) ((e x).symm v)
      rw [LinearMap.comp_apply, ha, ha, LinearIsometryEquiv.symm_apply_apply, LinearMap.smul_apply,
        ha, ← map_smul]
      exact congrArg (e z) this
    · obtain ⟨v, rfl⟩ := (e x).surjective v
      obtain ⟨w, rfl⟩ := (e y).surjective w
      rw [← he, ← he, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
      exact V.inner_map D D.2.adjoint v w

/-- The lowest weight of the trivial representations is zero. -/
theorem hasLowestWeight_lineRep (k : ℕ) : lineRep.HasLowestWeight k ↔ k = 0 := by
  constructor
  · rintro ⟨-, h⟩
    by_contra hk
    exact not_subsingleton ℂ (h (.empty false) (by
      show 0 < 2 * k
      omega))
  · rintro rfl
    exact ⟨⟨.empty true, rfl, (inferInstance : Nontrivial ℂ)⟩, fun x hx => absurd hx (by omega)⟩

/-- A representation that is zero has no lowest weight. -/
theorem not_hasLowestWeight_zero (k : ℕ) :
    ¬ (constRep ShadedObj.size (fun x y D => D.IsShaded x y) PUnit.{1}).HasLowestWeight k := by
  rintro ⟨⟨x, -, hx⟩, -⟩
  exact not_nontrivial PUnit hx

/-- Lowest weight vectors: everything without marked points, nothing at `[1]` in the trivial
representation. -/
theorem lowestWeightVectors_lineRep :
    lineRep.lowestWeightVectors (.empty true) = ⊤ ∧
      lineRep.lowestWeightVectors (.marked 1) = ⊥ := by
  constructor
  · simp only [HilbertRep.lowestWeightVectors, iInf_eq_top]
    intro y hy
    exact absurd hy (by simp [ShadedObj.size, ShadedObj.weight])
  · refine eq_bot_iff.2 fun v hv => ?_
    simp only [HilbertRep.lowestWeightVectors, Submodule.mem_iInf] at hv
    obtain ⟨D⟩ := exists_shadedDiagram (.marked 1) (.empty false)
    exact hv (.empty false) (by decide) D

/-- The radial diagram alone on two points has a representation of lowest weight one. -/
theorem exists_hasLowestWeight_one :
    ∃ V : HilbertRep.{0} (fun _ : Unit => 2) (fun _ _ D => D = Diagram.id 2) 1,
      V.HasLowestWeight 1 := by
  refine ⟨constRep _ _ ℂ, ⟨(), rfl, (inferInstance : Nontrivial ℂ)⟩, fun _ hx => ?_⟩
  change 2 < 2 * 1 at hx
  omega

/-- Without marked points every vector is a lowest weight vector. -/
theorem lowestWeightVectors_empty (δ : ℝ) (V : ShadedRep.{0} δ) (s : Bool) :
    V.lowestWeightVectors (.empty s) = ⊤ := by
  simp only [HilbertRep.lowestWeightVectors, iInf_eq_top]
  intro y hy
  exact absurd hy (by simp [ShadedObj.size, ShadedObj.weight])

/-- At an object with the fewest points every vector is a lowest weight vector. -/
theorem lowestWeightVectors_of_minimal :
    ∀ (X : Type) (size : X → ℕ) (Admissible : ∀ x y, Diagram (size x) (size y) → Prop) (δ : ℝ)
      (V : HilbertRep.{0} size Admissible δ) (x : X), (∀ y, size x ≤ size y) →
        V.lowestWeightVectors x = ⊤ := by
  intro X size Admissible δ V x hx
  simp only [HilbertRep.lowestWeightVectors, iInf_eq_top]
  intro y hy
  exact absurd hy (not_lt.2 (hx y))

/-- Two points can be capped off: in the unshaded category a nonzero vector at `1` need not be a
lowest weight vector. -/
theorem exists_unshadedRep_lowestWeightVectors_eq_bot :
    ∃ V : UnshadedRep.{0} 1, Nontrivial (V.space 1) ∧ V.lowestWeightVectors 1 = ⊥ := by
  refine ⟨constRep _ _ ℂ, (inferInstance : Nontrivial ℂ), eq_bot_iff.2 fun v hv => ?_⟩
  simp only [HilbertRep.lowestWeightVectors, Submodule.mem_iInf] at hv
  exact hv 0 (by decide) ⟨(cup.adjoint : Diagram 2 0), trivial⟩

/-- Unitary equivalence: the line with itself, and not with the plane. -/
theorem unitarilyEquivalent_values :
    lineRep.UnitarilyEquivalent lineRep ∧ ¬ lineRep.UnitarilyEquivalent planeRep := by
  refine ⟨⟨fun _ => LinearIsometryEquiv.refl ℂ ℂ, fun _ _ _ _ => rfl⟩, ?_⟩
  rintro ⟨U, -⟩
  have h := (U (.empty false)).toLinearEquiv.finrank_eq
  have h₁ : Module.finrank ℂ (lineRep.space (.empty false)) = 1 := Module.finrank_self ℂ
  have h₂ : Module.finrank ℂ (planeRep.space (.empty false)) = 2 := finrank_euclideanSpace_fin
  omega

/-- Isometric spaces do not suffice for unitary equivalence: with closed curves round the hole
as the diagrams, a line on which they act as one and a line on which they act as zero are not
equivalent. -/
theorem exists_not_unitarilyEquivalent_of_isometric :
    ∃ V W : HilbertRep.{0} (fun _ : Unit => 0) (fun _ _ _ => True) 1,
      (∀ x, Nonempty (V.space x ≃ₗᵢ[ℂ] W.space x)) ∧ ¬ V.UnitarilyEquivalent W := by
  let rep : ℝ → HilbertRep.{0} (fun _ : Unit => 0) (fun _ _ _ => True) 1 :=
    fun r =>
    { space := fun _ => ℂ
      map := fun D => ((r : ℂ) ^ D.1.loops) • ContinuousLinearMap.id ℂ ℂ
      map_eq_of_looselyEquivalent := fun D D' h => by
        obtain ⟨c, hc⟩ := h
        have hl : D'.1.loops = D.1.loops := by rw [← hc]; rfl
        rw [hl]
      map_id := fun _ _ => by
        show (r : ℂ) ^ (Diagram.id 0).loops • ContinuousLinearMap.id ℂ ℂ = _
        simp [Diagram.id]
      map_comp := fun E D h => by
        ext
        simp [Diagram.comp, pow_add, mul_comm, Gluing.essentialCircles, Gluing.contractibleCircles,
          Diagram.circles]
      inner_map := fun D _ v w => by
        show inner ℂ ((r : ℂ) ^ D.1.loops • v) w = inner ℂ v ((r : ℂ) ^ D.1.loops • w)
        rw [inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal] }
  refine ⟨rep 0, rep 1, fun _ => ⟨LinearIsometryEquiv.refl ℂ ℂ⟩, ?_⟩
  rintro ⟨U, hU⟩
  have h : U () ((((0 : ℝ) : ℂ) ^ 1) • (1 : ℂ)) = (((1 : ℝ) : ℂ) ^ 1) • U () (1 : ℂ) :=
    hU () () ⟨Diagram.concentric 1, trivial⟩ (1 : ℂ)
  rw [Complex.ofReal_zero, pow_one, zero_smul, map_zero, Complex.ofReal_one, one_pow,
    one_smul] at h
  exact one_ne_zero ((U ()).injective (h.symm.trans (map_zero (U ())).symm))

/-- The shaded diagrams form a category with involution: they contain the radial diagrams, and
glued or reflected shaded diagrams are shaded. So no law of a shaded representation is vacuous. -/
theorem shaded_category :
    (∀ x : ShadedObj, Diagram.IsShaded x x (Diagram.id x.size)) ∧
      (∀ (x y z : ShadedObj) (E : ShadedDiagram y z) (D : ShadedDiagram x y),
        Diagram.IsShaded x z (E.1.comp D.1)) ∧
      ∀ (x y : ShadedObj) (D : ShadedDiagram x y), Diagram.IsShaded y x D.1.adjoint :=
  ⟨Diagram.isShaded_id, fun _ _ _ E D => E.2.comp D.2, fun _ _ D => D.2.adjoint⟩

/-- Over a selection that contains the radial diagrams and is closed under gluing a representation
is a functor with each erased circle counted `δ`: a triple product does not depend on the
brackets. -/
theorem map_triple_of_closed {X : Type} {size : X → ℕ}
    {Admissible : ∀ x y, Diagram (size x) (size y) → Prop} {δ : ℝ}
    (V : HilbertRep.{u} size Admissible δ)
    (hcomp : ∀ {x y z} (E : {D // Admissible y z D}) (D : {D // Admissible x y D}),
      Admissible x z (E.1.comp D.1))
    {w x y z : X} (F : {D // Admissible y z D}) (E : {D // Admissible x y D})
    (D : {D // Admissible w x D}) :
    (V.map F).comp ((V.map E).comp (V.map D)) =
      (δ : ℂ) ^ (F.1.circles E.1 + (F.1.comp E.1).circles D.1) •
        V.map ⟨(F.1.comp E.1).comp D.1, hcomp ⟨F.1.comp E.1, hcomp F E⟩ D⟩ := by
  rw [← ContinuousLinearMap.comp_assoc, V.map_comp F E (hcomp F E), ContinuousLinearMap.smul_comp,
    V.map_comp ⟨F.1.comp E.1, hcomp F E⟩ D (hcomp ⟨F.1.comp E.1, hcomp F E⟩ D), smul_smul,
    pow_add]

/-- A cup followed by its cap is `δ` times the identity, in every representation. -/
theorem circle_eq_loopValue {δ : ℝ} (V : UnshadedRep.{u} δ) (v : V.space 0) :
    V.map (x := 1) (y := 0) ⟨cup.adjoint, trivial⟩
        (V.map (x := 0) (y := 1) ⟨cup, trivial⟩ v) = (δ : ℂ) • v := by
  have e : cup.adjoint.comp cup = Diagram.id 0 := by
    ext1
    · funext x
      rcases x with x | x <;> exact x.2.elim0
    · decide
  have hc : cup.adjoint.circles cup = 1 := by decide
  have h := DFunLike.congr_fun (V.map_comp (x := 0) (y := 1) (z := 0)
    ⟨cup.adjoint, trivial⟩ ⟨cup, trivial⟩ trivial) v
  have h' : V.map (x := 1) (y := 0) ⟨cup.adjoint, trivial⟩
      (V.map (x := 0) (y := 1) ⟨cup, trivial⟩ v) = (δ : ℂ) ^ cup.adjoint.circles cup •
        V.map (x := 0) (y := 0) ⟨cup.adjoint.comp cup, trivial⟩ v := h
  rw [h', hc, pow_one]
  congr 1
  have e' : (⟨cup.adjoint.comp cup, trivial⟩ : {D : Diagram (2 * 0) (2 * 0) // True}) =
      ⟨Diagram.id 0, trivial⟩ := Subtype.ext e
  rw [e']
  exact DFunLike.congr_fun (V.map_id 0 trivial) v

/-- Two diagrams that close up to one circle and the empty diagram act as `δ`. -/
theorem map_map_of_one_circle :
    ∀ (δ : ℝ) (V : UnshadedRep.{0} δ) (A : {D : Diagram (unshadedSize 1) (unshadedSize 0) // True})
      (B : {D : Diagram (unshadedSize 0) (unshadedSize 1) // True}) (v : V.space 0),
      A.1.circles B.1 = 1 → A.1.comp B.1 = Diagram.id (unshadedSize 0) →
        V.map A (V.map B v) = (δ : ℂ) • v := by
  intro δ V A B v hc he
  have h : V.map A (V.map B v) =
      (δ : ℂ) ^ A.1.circles B.1 • V.map ⟨A.1.comp B.1, trivial⟩ v :=
    DFunLike.congr_fun (V.map_comp A B trivial) v
  rw [h, hc, pow_one]
  congr 1
  rw [show (⟨A.1.comp B.1, trivial⟩ : {D : Diagram (unshadedSize 0) (unshadedSize 0) // True}) =
    ⟨Diagram.id _, trivial⟩ from Subtype.ext he]
  exact DFunLike.congr_fun (V.map_id 0 trivial) v

/-- Shaded diagrams that close up to one circle and the empty diagram act as `δ`. -/
theorem shaded_map_map_of_one_circle :
    ∀ (δ : ℝ) (V : ShadedRep.{0} δ) (A : {D // Diagram.IsShaded (.marked 1) (.empty false) D})
      (B : {D // Diagram.IsShaded (.empty false) (.marked 1) D}) (v : V.space (.empty false)),
      A.1.circles B.1 = 1 → A.1.comp B.1 = Diagram.id _ →
        V.map A (V.map B v) = (δ : ℂ) • v := by
  intro δ V A B v hc he
  have h : V.map A (V.map B v) =
      (δ : ℂ) ^ A.1.circles B.1 • V.map ⟨A.1.comp B.1, A.2.comp B.2⟩ v :=
    DFunLike.congr_fun (V.map_comp A B (A.2.comp B.2)) v
  rw [h, hc, pow_one]
  congr 1
  rw [show (⟨A.1.comp B.1, A.2.comp B.2⟩ : ShadedDiagram (.empty false) (.empty false)) =
    ⟨Diagram.id _, Diagram.isShaded_id _⟩ from Subtype.ext he]
  exact DFunLike.congr_fun (V.map_id (.empty false) (Diagram.isShaded_id _)) v

/-- A negative loop value leaves no vector at an empty boundary of the unshaded category, as
the square of the norm of a cup would be negative. -/
theorem unshaded_subsingleton_of_negative :
    ∀ V : UnshadedRep.{0} (-1), Subsingleton ((beta% ((fun {α : Type 1} {a b : α} (_ : a = b) => b)
      (HilbertRep.space.eq_def ℕ unshadedSize _ _ V) : ℕ → Type)) 0) := by
  intro V
  refine subsingleton_of_forall_eq (0 : V.space 0) fun v : V.space 0 => ?_
  have h := circle_eq_loopValue V v
  have i := V.inner_map (x := 0) (y := 1) ⟨cup, trivial⟩ trivial v
    (V.map (x := 0) (y := 1) ⟨cup, trivial⟩ v)
  rw [h, inner_smul_right] at i
  have n := congrArg Complex.re i
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at n
  norm_num [← Complex.ofReal_pow] at n
  exact norm_eq_zero.1 (by
    nlinarith [norm_nonneg v,
      sq_nonneg (‖V.map (x := 0) (y := 1) ⟨cup, trivial⟩ v‖)])

/-- A cup scales lengths by the square root of the loop value. -/
theorem norm_sq_map_of_one_circle :
    ∀ (δ : ℝ) (V : UnshadedRep.{0} δ) (A : {D : Diagram (unshadedSize 1) (unshadedSize 0) // True})
      (B : {D : Diagram (unshadedSize 0) (unshadedSize 1) // True}) (v : V.space 0),
      A.1 = B.1.adjoint → A.1.circles B.1 = 1 → A.1.comp B.1 = Diagram.id (unshadedSize 0) →
        ‖V.map B v‖ ^ 2 = δ * ‖v‖ ^ 2 := by
  intro δ V A B v hA hc he
  have i := V.inner_map B trivial v (V.map B v)
  rw [show (⟨B.1.adjoint, trivial⟩ : {D : Diagram (unshadedSize 1) (unshadedSize 0) // True}) = A
      from Subtype.ext hA.symm, map_map_of_one_circle δ V A B v hc he, inner_smul_right] at i
  have n := congrArg Complex.re i
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at n
  norm_num [← Complex.ofReal_pow] at n
  exact n

/-- In a representation of lowest weight `k` every vector at `2k` points is a lowest weight
vector. -/
theorem lowestWeightVectors_of_hasLowestWeight {X : Type} {size : X → ℕ}
    {Admissible : ∀ x y, Diagram (size x) (size y) → Prop} {δ : ℝ}
    (V : HilbertRep.{u} size Admissible δ) {k : ℕ} (hV : V.HasLowestWeight k) {x : X}
    (hx : size x = 2 * k) : V.lowestWeightVectors x = ⊤ := by
  simp only [HilbertRep.lowestWeightVectors, iInf_eq_top]
  intro y hy D
  have := hV.2 y (hx ▸ hy)
  exact eq_top_iff.2 fun v _ => LinearMap.mem_ker.2 (Subsingleton.elim _ _)

/-- A representation whose spaces are all zero is not irreducible. -/
theorem not_isIrreducible_of_subsingleton :
    ∀ (δ : ℝ) (V : UnshadedRep.{0} δ), (∀ m, Subsingleton (V.space m)) → ¬ V.IsIrreducible := by
  rintro δ V hV ⟨⟨x, hx⟩, -⟩
  exact (not_subsingleton (V.space x)) (hV x)

/-- So a cup and its cap fix a nonzero vector only at loop value one. -/
theorem loopValue_eq_one {δ : ℝ} (V : UnshadedRep.{u} δ) (v : V.space 0) (hv : v ≠ 0)
    (h : V.map (x := 1) (y := 0) ⟨cup.adjoint, trivial⟩
      (V.map (x := 0) (y := 1) ⟨cup, trivial⟩ v) = v) : δ = 1 := by
  have h1 : ((δ : ℂ) - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← circle_eq_loopValue V v, h, sub_self]
  rcases smul_eq_zero.1 h1 with h' | h'
  · exact_mod_cast sub_eq_zero.1 h'
  · exact absurd h' hv

/-- A whole turn of the inner circle acts as the identity. -/
theorem map_full_turn {δ : ℝ} (V : UnshadedRep.{u} δ) (m : ℕ) :
    V.map ⟨Diagram.rotation (2 * m) (2 * m : ℕ), trivial⟩ = ContinuousLinearMap.id ℂ _ := by
  rw [← V.map_id m trivial]
  exact (V.map_eq_of_looselyEquivalent (x := m) (y := m) ⟨Diagram.id _, trivial⟩
    ⟨Diagram.rotation _ _, trivial⟩ ⟨1, by simp [Diagram.twist, Diagram.rotation]⟩).symm

/-- The shaded diagrams contain the radial ones and are closed under composition and reflection,
so every law of a shaded representation applies to all shaded diagrams. -/
theorem shadedRep_laws {δ : ℝ} (V : ShadedRep.{u} δ) {x y z : ShadedObj} (E : ShadedDiagram y z)
    (D : ShadedDiagram x y) (v : V.space x) (w : V.space y) :
    V.map ⟨Diagram.id x.size, Diagram.isShaded_id x⟩ v = v ∧
      (V.map E).comp (V.map D) =
        (δ : ℂ) ^ E.1.circles D.1 • V.map ⟨E.1.comp D.1, E.2.comp D.2⟩ ∧
      inner ℂ (V.map D v) w = inner ℂ v (V.map ⟨D.1.adjoint, D.2.adjoint⟩ w) :=
  ⟨by rw [V.map_id]; rfl, V.map_comp E D (E.2.comp D.2), V.inner_map D D.2.adjoint v w⟩

/-- The adjoint of a rotation is the inverse rotation. -/
theorem inner_rotation {δ : ℝ} (V : UnshadedRep.{u} δ) (m : ℕ) (c : ℤ) (v w : V.space m) :
    inner ℂ (V.map ⟨Diagram.rotation (2 * m) c, trivial⟩ v) w =
      inner ℂ v (V.map ⟨Diagram.rotation (2 * m) (-c), trivial⟩ w) := by
  rw [V.inner_map ⟨Diagram.rotation (2 * m) c, trivial⟩ trivial]
  simp only [(DiagramSanity.adjoint_rotation (2 * m) c).1]

/-- There are representations of the unshaded category at loop value three, in which the rotation
by one point is not the identity. -/
theorem exists_unshadedRep_three :
    ∃ (V : UnshadedRep.{0} ((3 : ℕ) : ℝ)) (v : V.space 1),
      V.map ⟨Diagram.rotation (unshadedSize 1) 1, trivial⟩ v ≠ v := by
  refine ⟨spinRep unshadedSize _ 3, EuclideanSpace.single ![0, 1] (1 : ℂ), fun h => ?_⟩
  let f : Fin 2 → Fin 3 := ![0, 1]
  have h' : (Matrix.toEuclideanLin (spinMatrix 3 (Diagram.rotation 2 1))
      (EuclideanSpace.single f (1 : ℂ))).ofLp f = (EuclideanSpace.single f (1 : ℂ)).ofLp f :=
    congrArg (fun v : EuclideanSpace ℂ (Fin 2 → Fin 3) => v.ofLp f) h
  have e : spinMatrix 3 (Diagram.rotation 2 1) f f = 0 := by
    refine if_neg fun hk => ?_
    have := hk (Sum.inl 0)
    exact absurd this (by decide)
  simp [Matrix.toEuclideanLin_apply, e] at h'

/-- There is a representation of the shaded category at loop value three with lowest weight two,
in which the rotation acts as `-1` on a nonzero lowest weight space. -/
theorem exists_shadedRep_three :
    ∃ V : ShadedRep.{0} ((3 : ℕ) : ℝ), V.HasLowestWeight 2 ∧
      Nontrivial (V.space (.marked 2)) ∧
        ∀ v, V.map (ShadedDiagram.rho 2) v = (-1 : ℂ) • v :=
  ⟨signTwoRep, hasLowestWeight_signTwoRep,
    ⟨⟨signVector, signVector_mem⟩, 0, fun h => signVector_ne_zero (congrArg Subtype.val h)⟩,
    map_rho_signTwoRep⟩

/-- Forgetting the shading loses nothing of the source's notion: read at `weight`, a representation
of the unshaded category is one of the shaded category, with the same operators on the shaded
diagrams. -/
theorem exists_shadedRep_of_unshadedRep {δ : ℝ} (V : UnshadedRep.{u} δ) :
    ∃ W : ShadedRep.{u} δ, ∃ e : ∀ a, W.space a ≃ₗᵢ[ℂ] V.space a.weight,
      ∀ (a b : ShadedObj) (D : ShadedDiagram a b) (v : W.space a),
        e b (W.map D v) = V.map (x := a.weight) (y := b.weight) ⟨D.1, trivial⟩ (e a v) :=
  ⟨{ space := fun a => V.space a.weight
     map := fun {a b} D => V.map (x := a.weight) (y := b.weight) ⟨D.1, trivial⟩
     map_eq_of_looselyEquivalent := fun D D' h =>
       V.map_eq_of_looselyEquivalent ⟨D.1, trivial⟩ ⟨D'.1, trivial⟩ h
     map_id := fun a _ => V.map_id a.weight trivial
     map_comp := fun {a b c} E D _ =>
       V.map_comp (x := a.weight) (y := b.weight) (z := c.weight) ⟨E.1, trivial⟩ ⟨D.1, trivial⟩
         trivial
     inner_map := fun {a b} D _ v w =>
       V.inner_map (x := a.weight) (y := b.weight) ⟨D.1, trivial⟩ trivial v w },
   fun _ => LinearIsometryEquiv.refl ℂ _, fun _ _ _ _ => rfl⟩

/-- A lowest weight vector is killed by every diagram to fewer points. -/
theorem map_eq_zero_of_mem_lowestWeightVectors {X : Type} {size : X → ℕ}
    {Admissible : ∀ x y, Diagram (size x) (size y) → Prop} {δ : ℝ}
    (V : HilbertRep.{u} size Admissible δ) {x y : X} {v : V.space x}
    (hv : v ∈ V.lowestWeightVectors x) (hy : size y < size x) (D : {D // Admissible x y D}) :
    V.map D v = 0 := by
  simp only [HilbertRep.lowestWeightVectors, Submodule.mem_iInf] at hv
  exact LinearMap.mem_ker.1 (hv y hy D)

/-- Lowest weight vectors are carried to lowest weight vectors by the diagrams that keep the
number of points, the rotations among them, when the selection is closed under gluing. -/
theorem map_mem_lowestWeightVectors {X : Type} {size : X → ℕ}
    {Admissible : ∀ x y, Diagram (size x) (size y) → Prop} {δ : ℝ}
    (V : HilbertRep.{u} size Admissible δ)
    (hcomp : ∀ {x y z} (E : {D // Admissible y z D}) (D : {D // Admissible x y D}),
      Admissible x z (E.1.comp D.1))
    {x x' : X} (hx : size x' = size x) (D : {D // Admissible x x' D}) {v : V.space x}
    (hv : v ∈ V.lowestWeightVectors x) : V.map D v ∈ V.lowestWeightVectors x' := by
  simp only [HilbertRep.lowestWeightVectors, Submodule.mem_iInf]
  intro y hy E
  have h : V.map E (V.map D v) =
      (δ : ℂ) ^ E.1.circles D.1 • V.map ⟨E.1.comp D.1, hcomp E D⟩ v :=
    DFunLike.congr_fun (V.map_comp E D (hcomp E D)) v
  refine LinearMap.mem_ker.2 (h.trans ?_)
  rw [map_eq_zero_of_mem_lowestWeightVectors V hv (hx ▸ hy), smul_zero]

/-- In the unshaded category a turn by any number of points keeps the lowest weight vectors. -/
theorem rotation_mem_lowestWeightVectors {δ : ℝ} (V : UnshadedRep.{u} δ) (m : ℕ) (c : ℤ)
    {v : V.space m} (hv : v ∈ V.lowestWeightVectors m) :
    V.map ⟨Diagram.rotation (unshadedSize m) c, trivial⟩ v ∈ V.lowestWeightVectors m :=
  map_mem_lowestWeightVectors V (fun _ _ => trivial) rfl _ hv

/-- When the selection is closed under reflection the lowest weight vectors are the vectors
orthogonal to everything that comes from fewer points. -/
theorem mem_lowestWeightVectors_iff_orthogonal {X : Type} {size : X → ℕ}
    {Admissible : ∀ x y, Diagram (size x) (size y) → Prop} {δ : ℝ}
    (V : HilbertRep.{u} size Admissible δ)
    (hadj : ∀ {x y} (D : {D // Admissible x y D}), Admissible y x D.1.adjoint)
    {x : X} (v : V.space x) :
    v ∈ V.lowestWeightVectors x ↔
      ∀ y, size y < size x → ∀ (E : {D // Admissible y x D}) (w : V.space y),
        inner ℂ (V.map E w) v = 0 := by
  refine ⟨fun hv y hy E w => ?_, fun h => ?_⟩
  · rw [V.inner_map E (hadj E) w v, map_eq_zero_of_mem_lowestWeightVectors V hv hy,
      inner_zero_right]
  · simp only [HilbertRep.lowestWeightVectors, Submodule.mem_iInf]
    intro y hy D
    refine LinearMap.mem_ker.2 ((inner_self_eq_zero (𝕜 := ℂ)).1 ?_)
    have h' := h y hy ⟨D.1.adjoint, hadj D⟩ (V.map D v)
    show inner ℂ (V.map D v) (V.map D v) = 0
    rw [V.inner_map D (hadj D) v (V.map D v), ← inner_conj_symm, h', map_zero]

/-- An irreducible representation of lowest weight `k` has lowest weight vectors at `k` alone:
every other nonzero vector is the image of something with fewer points. -/
theorem lowestWeightVectors_eq_bot_of_lt {δ : ℝ} (V : UnshadedRep.{u} δ)
    (hfd : V.IsFiniteDimensional) (hirr : V.IsIrreducible) {k m : ℕ} (hk : V.HasLowestWeight k)
    (hm : k < m) : V.lowestWeightVectors m = ⊥ := by
  obtain ⟨⟨x, hx, hnt⟩, -⟩ := hk
  obtain rfl : x = k := by simp only [unshadedSize] at hx; omega
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : V.space x)
  refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot ℂ).2 ((inner_self_eq_zero (𝕜 := ℂ)).1 ?_)
  have hle : Submodule.span ℂ
      (Set.range fun D : Diagram (2 * x) (2 * m) => V.mapDiagram D ξ) ≤ (ℂ ∙ v)ᗮ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2
      ((mem_lowestWeightVectors_iff_orthogonal V (fun _ => trivial) v).1 hv x
        (by simp only [unshadedSize]; omega) ⟨D, trivial⟩ ξ)
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.1
    (hle ((V.span_mapDiagram_eq_top hfd hirr hξ m).ge Submodule.mem_top))

/-- A colouring of two points by different colours is a nonzero lowest weight vector, one by
equal colours is none: there is a representation with lowest weight vectors at a positive weight
that are neither all vectors nor zero. -/
theorem exists_proper_lowestWeightVectors :
    ∃ V : UnshadedRep.{0} ((3 : ℕ) : ℝ),
      V.lowestWeightVectors 1 ≠ ⊥ ∧ V.lowestWeightVectors 1 ≠ ⊤ ∧ Nontrivial (V.space 0) := by
  let f : Fin 2 → Fin 3 := ![0, 1]
  let f₀ : Fin 2 → Fin 3 := ![0, 0]
  refine ⟨spinRep unshadedSize _ 3, fun h => ?_, fun h => ?_,
    ⟨EuclideanSpace.single ![] (1 : ℂ), 0, fun h => ?_⟩⟩
  · let v : (spinRep unshadedSize (fun _ _ _ => True) 3).space 1 :=
      (EuclideanSpace.single f (1 : ℂ) : EuclideanSpace ℂ (Fin 2 → Fin 3))
    have hv : v ∈ (spinRep unshadedSize (fun _ _ _ => True) 3).lowestWeightVectors 1 := by
      simp only [HilbertRep.lowestWeightVectors, Submodule.mem_iInf]
      intro y hy D
      refine LinearMap.mem_ker.2 (PiLp.ext fun g => ?_)
      show (Matrix.toEuclideanLin (spinMatrix 3 D.1) (EuclideanSpace.single f (1 : ℂ))).ofLp g = 0
      have hproper : IsProper f := by
        rintro ⟨q, i⟩ e
        have hi : (Point.shift 1 ((q, i) : Point 2)).2 = i + 1 := by
          apply Fin.ext
          fin_cases i <;> simp [Point.shift, Point.pos] <;> omega
        rw [hi] at e
        change f i = f (i + 1) at e
        revert e
        fin_cases i <;> decide
      have hlt : D.1.throughCount ≠ unshadedSize 1 :=
        ne_of_lt (lt_of_le_of_lt D.1.throughCount_le hy)
      simp [Matrix.toEuclideanLin_apply,
        spinMatrix_eq_zero_of_isProper D.1 hlt hproper g]
    rw [h] at hv
    have hv0 : v = 0 := (Submodule.mem_bot ℂ).1 hv
    have h' : (EuclideanSpace.single f (1 : ℂ)).ofLp f =
        (0 : EuclideanSpace ℂ (Fin 2 → Fin 3)).ofLp f :=
      congrArg (fun w : EuclideanSpace ℂ (Fin 2 → Fin 3) => w.ofLp f) hv0
    simp at h'
  · let v : (spinRep unshadedSize (fun _ _ _ => True) 3).space 1 :=
      (EuclideanSpace.single f₀ (1 : ℂ) : EuclideanSpace ℂ (Fin 2 → Fin 3))
    have hv : v ∈ (spinRep unshadedSize (fun _ _ _ => True) 3).lowestWeightVectors 1 :=
      h.ge Submodule.mem_top
    have hv0 := map_eq_zero_of_mem_lowestWeightVectors
      (spinRep unshadedSize (fun _ _ _ => True) 3) (x := 1) (y := 0) hv (by decide)
      ⟨(cup.adjoint : Diagram 2 0), trivial⟩
    have h' := congrArg (fun v : EuclideanSpace ℂ (Fin 0 → Fin 3) => v.ofLp ![]) hv0
    have e : spinMatrix 3 cup.adjoint ![] f₀ = 1 := by
      refine (if_pos ?_).trans (by norm_num [show cup.adjoint.loops = 0 from rfl])
      intro x
      rcases x with i | i
      · fin_cases i <;> rfl
      · exact i.elim0
    change (Matrix.toEuclideanLin (spinMatrix 3 cup.adjoint)
      (EuclideanSpace.single f₀ (1 : ℂ))).ofLp ![] = 0 at h'
    simp [Matrix.toEuclideanLin_apply, e] at h'
  · have h' := congrArg (fun v : EuclideanSpace ℂ (Fin 0 → Fin 3) => v.ofLp ![]) h
    simp at h'
    exact one_ne_zero h'

/-- All spaces may be at most lines without the representation being irreducible: at loop value
zero the lines at the two empty boundaries are separate invariant families. -/
theorem exists_lines_not_irreducible :
    ∃ V : ShadedRep.{0} 0, V.IsFiniteDimensional ∧
      (∀ x, Module.finrank ℂ (V.space x) ≤ 1) ∧ (∃ x, Nontrivial (V.space x)) ∧
        ¬ V.IsIrreducible := by
  let S : Bool → Submodule ℂ ℂ := fun _ => ⊤
  refine ⟨emptyRep S fun _ => isClosed_univ, fun x => ?_, fun x => ?_,
    ⟨.empty false, ⟨⟨1, Submodule.mem_top⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩,
    fun h => ?_⟩
  · exact FiniteDimensional.finiteDimensional_submodule (emptyPart S x)
  · exact (Submodule.finrank_le (emptyPart S x)).trans (Module.finrank_self ℂ).le
  · let W : ∀ x, Submodule ℂ ((emptyRep S fun _ => isClosed_univ).space x) := fun x =>
      if x = .empty false then ⊤ else ⊥
    have hW : (emptyRep S fun _ => isClosed_univ).IsInvariantFamily W := by
      refine ⟨fun x => ?_, fun x y D v hv => ?_⟩
      · simp only [W]; split <;> simp
      · by_cases hy : y = .empty false
        · simp [W, hy]
        · by_cases hx : x = .empty false
          · have : emptyCoeff D.1 = 0 := by
              refine if_neg fun hc => hy ?_
              subst hx
              rcases y with s | k
              · have := (ShadedDiagram.exists_eq_concentric D).2
                rw [hc.2.2] at this
                simpa using this
              · exact absurd hc.2.1 (by simp [ShadedObj.weight])
            have e : (emptyRep S fun _ => isClosed_univ).map D v = 0 :=
              Subtype.ext (show emptyCoeff D.1 • (show ℂ from v.1) = 0 by rw [this, zero_smul])
            rw [e]
            exact zero_mem _
          · simp only [W, if_neg hx, Submodule.mem_bot] at hv
            rw [hv, map_zero]
            exact zero_mem _
    rcases h.2 W hW with h' | h'
    · have h'' : (⊤ : Submodule ℂ (emptyPart S (.empty false))) = ⊥ :=
        (if_pos rfl).symm.trans (h' (.empty false))
      have h1 : (⟨1, Submodule.mem_top⟩ : emptyPart S (.empty false)) ∈
          (⊥ : Submodule ℂ (emptyPart S (.empty false))) := h'' ▸ Submodule.mem_top
      exact one_ne_zero (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h1))
    · have h'' : (⊥ : Submodule ℂ (emptyPart S (.empty true))) = ⊤ :=
        (if_neg (by decide)).symm.trans (h' (.empty true))
      have h1 : (⟨1, Submodule.mem_top⟩ : emptyPart S (.empty true)) ∈
          (⊥ : Submodule ℂ (emptyPart S (.empty true))) := h''.symm ▸ Submodule.mem_top
      exact one_ne_zero (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h1))

/-- One line at one empty boundary is irreducible at loop value zero. -/
theorem exists_irreducible_zero :
    ∃ V : ShadedRep.{0} 0, V.IsIrreducible ∧ Nontrivial (V.space (.empty false)) ∧
      Subsingleton (V.space (.empty true)) ∧
        ∀ s, V.map (ShadedDiagram.doubleLoop s) = 0 := by
  let S : Bool → Submodule ℂ ℂ := fun s => if s then ⊥ else ⊤
  have hS : ∀ s, IsClosed (S s : Set ℂ) := fun s => by cases s <;> simp [S]
  have hn : Nontrivial ((emptyRep S hS).space (.empty false)) :=
    ⟨⟨1, Submodule.mem_top⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩
  have hz : ∀ x, x ≠ .empty false → ∀ v : (emptyRep S hS).space x, v = 0 := by
    rintro ((_ | _) | k) hx v
    · exact absurd rfl hx
    · exact Subtype.ext ((Submodule.mem_bot ℂ).1 v.2)
    · exact Subtype.ext ((Submodule.mem_bot ℂ).1 v.2)
  refine ⟨emptyRep S hS, ⟨⟨_, hn⟩, fun W hW => ?_⟩, hn,
    ⟨fun a b => by rw [hz _ (by decide) a, hz _ (by decide) b]⟩, fun s => ?_⟩
  · by_cases h : W (.empty false) = ⊥
    · refine Or.inl fun x => eq_bot_iff.2 fun v hv => ?_
      by_cases hx : x = .empty false
      · subst hx; exact h ▸ hv
      · rw [hz x hx v]; exact zero_mem _
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      refine Or.inr fun x => Submodule.eq_top_iff'.2 fun w => ?_
      by_cases hx : x = .empty false
      · subst hx
        have hv1 : (v.1 : ℂ) ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
        have e : ((w.1 : ℂ) / v.1) • v = w := Subtype.ext (div_mul_cancel₀ _ hv1)
        exact e ▸ (W _).smul_mem _ hv
      · rw [hz x hx w]; exact zero_mem _
  · refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    show emptyCoeff (Diagram.concentric 2) • (show ℂ from v.1) = 0
    simp [emptyCoeff, Diagram.concentric]

/-- An irreducible representation at loop value three generated by a lowest weight vector on
which the rotation acts as `-1`: its weight is two. -/
theorem exists_irreducible_three :
    ∃ V : ShadedRep.{0} ((3 : ℕ) : ℝ), V.IsIrreducible ∧ V.HasLowestWeight 2 ∧
      ∃ v : V.space (.marked 2), v ≠ 0 ∧ V.map (ShadedDiagram.rho 2) v = (-1 : ℂ) • v := by
  obtain ⟨V, hV, hi⟩ := Invariant.exists_irreducible_of_carriesPositiveForm
    (Invariant.rotation 2 (-1)) (show (-1 : ℂ) ^ ((2 : ℕ+) : ℕ) = 1 by norm_num)
    carriesPositiveForm_two_neg_one
  obtain ⟨⟨x, hx, hn⟩, hlow⟩ := hi.1
  obtain rfl : x = .marked 2 := by
    rcases x with s | j
    · simp [ShadedObj.size, ShadedObj.weight] at hx
    · have : j = 2 := PNat.eq (by
        change 2 * (j : ℕ) = 2 * 2 at hx
        show (j : ℕ) = 2
        omega)
      rw [this]
  obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.marked 2))
  exact ⟨V, hV, hi.1, v, hv, hi.2 v (HilbertRep.mem_lowestWeightVectors hi.1 v)⟩

/-- The orthogonal complements of an invariant family form an invariant family, so a
representation that is not irreducible decomposes. -/
theorem orthogonal_isInvariantFamily {δ : ℝ} (V : ShadedRep.{u} δ)
    (W : ∀ x, Submodule ℂ (V.space x)) (hW : V.IsInvariantFamily W) :
    V.IsInvariantFamily fun x => (W x)ᗮ := by
  refine ⟨fun x => (W x).isClosed_orthogonal, fun x y D v hv => ?_⟩
  refine (Submodule.mem_orthogonal' _ _).2 fun w hw => ?_
  rw [V.inner_map D D.2.adjoint]
  exact (Submodule.mem_orthogonal' _ _).1 hv _ (hW.2 y x ⟨D.1.adjoint, D.2.adjoint⟩ w hw)

/-- Unitary equivalence is symmetric and transitive. -/
theorem unitarilyEquivalent_symm_trans {δ : ℝ} (U V W : ShadedRep.{u} δ)
    (h : U.UnitarilyEquivalent V) :
    V.UnitarilyEquivalent U ∧ (V.UnitarilyEquivalent W → U.UnitarilyEquivalent W) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨fun x => (f x).symm, fun x y D a => ?_⟩, fun ⟨g, hg⟩ =>
    ⟨fun x => (f x).trans (g x), fun x y D a => ?_⟩⟩
  · rw [LinearIsometryEquiv.symm_apply_eq, hf, LinearIsometryEquiv.apply_symm_apply]
  · simp [hf, hg]

/-- The trivial representations on two different lines are equivalent. -/
theorem unitarilyEquivalent_lines :
    lineRep.UnitarilyEquivalent
      (constRep ShadedObj.size (fun x y D => D.IsShaded x y) (EuclideanSpace ℂ (Fin 1))) :=
  ⟨fun _ => (OrthonormalBasis.singleton (Fin 1) ℂ).repr, fun _ _ _ _ => rfl⟩

/-- One of the two empty boundaries suffices for lowest weight zero. -/
theorem exists_hasLowestWeight_zero_one_sided :
    ∃ V : ShadedRep.{0} 0, V.HasLowestWeight 0 ∧ Subsingleton (V.space (.empty true)) := by
  obtain ⟨V, -, hn, hs, -⟩ := exists_irreducible_zero
  exact ⟨V, ⟨⟨.empty false, rfl, hn⟩, fun x hx => absurd hx (by omega)⟩, hs⟩

/-- A representation of the shaded category may have vectors at one empty boundary and none at
the other. -/
theorem exists_nontrivial_at_one_empty_boundary :
    ∃ V : ShadedRep.{0} 0,
      Nontrivial ((beta% ((fun {α : Type 1} {a b : α} (_ : a = b) => b)
        (HilbertRep.space.eq_def ShadedObj ShadedObj.size _ _ V) : ShadedObj → Type))
          (.empty false)) ∧
      Subsingleton ((beta% ((fun {α : Type 1} {a b : α} (_ : a = b) => b)
        (HilbertRep.space.eq_def ShadedObj ShadedObj.size _ _ V) : ShadedObj → Type))
          (.empty true)) := by
  obtain ⟨V, -, hn, hs, -⟩ := exists_irreducible_zero
  exact ⟨V, hn, hs⟩

/-- Some spaces may be finite-dimensional without the representation being so. -/
theorem exists_partly_finiteDimensional :
    ∃ V : ShadedRep.{0} 0, (∃ x, FiniteDimensional ℂ (V.space x)) ∧
      ¬ V.IsFiniteDimensional := by
  let S : Bool → Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) := fun s => if s then ⊥ else ⊤
  have hS : ∀ s, IsClosed (S s : Set (lp (fun _ : ℕ => ℂ) 2)) := fun s => by cases s <;> simp [S]
  refine ⟨emptyRep S hS, ⟨.empty true, ?_⟩, fun h => ?_⟩
  · exact inferInstanceAs (FiniteDimensional ℂ (⊥ : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2)))
  · have h' : FiniteDimensional ℂ (⊤ : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2)) := h (.empty false)
    have : FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) :=
      Submodule.topEquiv.finiteDimensional
    have hli : LinearIndependent ℂ (fun i : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ)) := by
      refine (orthonormal_iff_ite.2 fun i j => ?_ : Orthonormal ℂ
        (fun i : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ))).linearIndependent
      rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
      split <;> simp
    exact @not_finite ℕ inferInstance hli.finite

/-- Representations with lines everywhere need not be equivalent: the closed curve around the
hole may act as `1` or as `-1`. -/
theorem exists_same_dimensions_not_equivalent :
    ∃ V W : UnshadedRep.{0} 1, (∀ m, Nonempty (V.space m ≃ₗᵢ[ℂ] W.space m)) ∧
      ¬ V.UnitarilyEquivalent W := by
  refine ⟨constRep _ _ ℂ, signRep, fun _ => ⟨LinearIsometryEquiv.refl ℂ ℂ⟩, ?_⟩
  rintro ⟨U, hU⟩
  let D : {D : Diagram (unshadedSize 0) (unshadedSize 0) // True} := ⟨Diagram.concentric 1, trivial⟩
  let one : (constRep unshadedSize (fun _ _ _ => True) ℂ).space 0 := (1 : ℂ)
  have h := hU 0 0 D one
  have e : (Diagram.concentric 1).crossingParity = 1 := by
    simp [Diagram.crossingParity, Diagram.concentric, Winding.crossParity]
  have h' : U 0 one = paritySign (Diagram.concentric 1).crossingParity • U 0 one := h
  rw [e, paritySign, if_neg (by decide), neg_one_smul] at h'
  have h0 : U 0 one = 0 := by
    have h2 : (2 : ℂ) • U 0 one = 0 := by rw [two_smul]; nth_rw 1 [h']; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  exact one_ne_zero (α := ℂ) ((U 0).map_eq_zero_iff.1 h0)

/-- The object `m` has `2m` marked points, as many as `[m]` in the shaded category. -/
theorem unshadedSize_values (k : ℕ+) :
    unshadedSize 0 = 0 ∧ unshadedSize 3 = 6 ∧ unshadedSize k = (ShadedObj.marked k).size :=
  ⟨rfl, rfl, rfl⟩

/-- In every representation of the unshaded category one turnback closed by its reflection
multiplies by `δ` and two by `δ ^ 2`, the powers of the numbers of circles erased. -/
theorem map_turnbacks {δ : ℝ} (V : UnshadedRep.{u} δ) (v : V.space 0) :
    V.map ⟨(turnbacks 0 1 0).adjoint, trivial⟩
        (V.map (y := 1) ⟨turnbacks 0 1 0, trivial⟩ v) = (δ : ℂ) • v ∧
      V.map ⟨(turnbacks 0 2 0).adjoint, trivial⟩
        (V.map (y := 2) ⟨turnbacks 0 2 0, trivial⟩ v) = (δ : ℂ) ^ 2 • v := by
  have key : ∀ (m c : ℕ) (B : Diagram (unshadedSize 0) (unshadedSize m)),
      B.adjoint.circles B = c → (B.adjoint.comp B).loops = 0 →
      V.map ⟨B.adjoint, trivial⟩ (V.map (y := m) ⟨B, trivial⟩ v) = (δ : ℂ) ^ c • v := by
    intro m c B hc hl
    have h : V.map ⟨B.adjoint, trivial⟩ (V.map (y := m) ⟨B, trivial⟩ v) =
        (δ : ℂ) ^ B.adjoint.circles B • V.map ⟨B.adjoint.comp B, trivial⟩ v :=
      DFunLike.congr_fun (V.map_comp ⟨B.adjoint, trivial⟩ ⟨B, trivial⟩ trivial) v
    have e : B.adjoint.comp B = Diagram.id (unshadedSize 0) := by
      refine Diagram.ext (funext fun u => ?_) (hl.trans rfl)
      rcases u with u | u <;> exact (u.2 : Fin 0).elim0
    rw [h, hc, show (⟨B.adjoint.comp B, trivial⟩ :
      {D : Diagram (unshadedSize 0) (unshadedSize 0) // True}) = ⟨Diagram.id _, trivial⟩
        from Subtype.ext e, V.map_id 0 trivial]
    rfl
  exact ⟨by simpa using key 1 1 (turnbacks 0 1 0) (by decide) (by decide),
    key 2 2 (turnbacks 0 2 0) (by decide) (by decide)⟩

/-- At loop value three the factor is nine: some vector of the spin representation is sent to
nine times itself by two turnbacks and their reflection, and not to itself. -/
theorem exists_map_turnbacks_eq_nine :
    ∃ (V : UnshadedRep.{0} ((3 : ℕ) : ℝ)) (v : V.space 0), v ≠ 0 ∧
      V.map ⟨(turnbacks 0 2 0).adjoint, trivial⟩
        (V.map (y := 2) ⟨turnbacks 0 2 0, trivial⟩ v) = (9 : ℂ) • v := by
  let w : EuclideanSpace ℂ (Fin 0 → Fin 3) := EuclideanSpace.single (fun _ => 0) (1 : ℂ)
  have hw : w ≠ 0 := by simp [w]
  refine ⟨spinRep unshadedSize _ 3, w, hw, ?_⟩
  refine ((map_turnbacks (spinRep unshadedSize (fun _ _ _ => True) 3) w).2).trans ?_
  norm_num

/-- The Temperley–Lieb planar algebra at loop value three, realised inside the spin model, as a
Hilbert representation: it is generated by a unit vector at `0⁺`, is irreducible of lowest
weight zero, two closed curves around the hole act as `9`, and the inner product of the images
of two diagrams is `3` to the number of all closed curves of `D* ∘ D'`. -/
theorem exists_trivialModule_three :
    ∃ (V : ShadedRep.{0} ((3 : ℕ) : ℝ)) (ξ : V.space (.empty false)),
      V.IsIrreducible ∧ V.IsFiniteDimensional ∧ V.HasLowestWeight 0 ∧
      V.map (ShadedDiagram.doubleLoop false) ξ = (9 : ℂ) • ξ ∧
      ∀ x (D D' : ShadedDiagram (.empty false) x),
        inner ℂ (V.map D ξ) (V.map D' ξ) =
          ((3 : ℕ) : ℂ) ^ (D.1.adjoint.circles D'.1 + (D.1.adjoint.comp D'.1).loops) := by
  classical
  let U : ShadedRep.{0} ((3 : ℕ) : ℝ) := spinRep ShadedObj.size _ 3
  let w : EuclideanSpace ℂ (Fin 0 → Fin 3) := EuclideanSpace.single (fun _ => 0) (1 : ℂ)
  let ξ : U.space (.empty false) := w
  have hw : w ≠ 0 := by simp [w]
  have hU : U.IsFiniteDimensional := fun x =>
    inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Fin x.size → Fin 3)))
  have hscal : ∀ G : ShadedDiagram (.empty false) (.empty false),
      U.map G ξ = ((3 : ℕ) : ℂ) ^ G.1.loops • ξ := by
    suffices h : ∀ G : Diagram 0 0,
        Matrix.toEuclideanLin (spinMatrix 3 G) w = ((3 : ℕ) : ℂ) ^ G.loops • w from fun G => h G.1
    intro G
    have hM : spinMatrix 3 G = ((3 : ℕ) : ℂ) ^ G.loops •
        (1 : Matrix (Fin 0 → Fin 3) (Fin 0 → Fin 3) ℂ) := by
      ext g f
      obtain rfl : g = f := Subsingleton.elim g f
      have h : Keeps (Winding.wind G) (Sum.elim g g) := by
        rintro (x | x) <;> exact x.elim0
      refine (if_pos h).trans ?_
      simp [Matrix.smul_apply]
    rw [hM, map_smul, LinearMap.smul_apply]
    exact congrArg (_ • ·) (by simp [Matrix.toEuclideanLin_apply, w])
  have hid : Diagram.IsShaded (.empty false) (.empty false) (Diagram.id _) :=
    Diagram.isShaded_id _
  let V := cyclicRep (fun E D => E.2.comp D.2) U hU ξ
  refine ⟨V, ⟨ξ, self_mem_cyclicSpace U hid⟩,
    isIrreducible_cyclicRep _ U hU hid (fun D => D.2.adjoint) hw
      fun D => Submodule.mem_span_singleton.2 ⟨_, (hscal D).symm⟩,
    isFiniteDimensional_cyclicRep _ U hU ξ,
    hasLowestWeight_cyclicRep _ U hU hid hw rfl fun y hy => absurd hy (Nat.not_lt_zero _), ?_, ?_⟩
  · refine Subtype.ext ((hscal (ShadedDiagram.doubleLoop false)).trans ?_)
    show ((3 : ℕ) : ℂ) ^ 2 • ξ = (9 : ℂ) • ξ
    norm_num
  · intro x D D'
    show inner ℂ (U.map D ξ) (U.map D' ξ) = _
    have h : U.map ⟨D.1.adjoint, D.2.adjoint⟩ (U.map D' ξ) =
        (((3 : ℕ) : ℝ) : ℂ) ^ D.1.adjoint.circles D'.1 •
          U.map ⟨D.1.adjoint.comp D'.1, D.2.adjoint.comp D'.2⟩ ξ :=
      DFunLike.congr_fun (U.map_comp ⟨D.1.adjoint, D.2.adjoint⟩ D' (D.2.adjoint.comp D'.2)) ξ
    rw [U.inner_map D D.2.adjoint, h, hscal, smul_smul, inner_smul_right, pow_add,
      Complex.ofReal_natCast]
    have h1 : inner ℂ ξ ξ = (1 : ℂ) := by
      show inner ℂ w w = (1 : ℂ)
      simp [w]
    rw [h1, mul_one]

/-- At every loop value above two the unshaded category has, for every `k`, an irreducible
representation of lowest weight `k`, with spaces of dimension `(2n + 2k).choose n` at the object
`n + k`. -/
theorem exists_irreducible_unshaded :
    ∀ δ : ℝ, 2 < δ → ∀ k : ℕ, ∃ V : UnshadedRep.{0} δ,
      V.IsFiniteDimensional ∧ V.IsIrreducible ∧ V.HasLowestWeight k ∧
        ∀ n, Module.finrank ℂ (V.space (n + k)) = (2 * n + 2 * k).choose n := by
  intro δ hδ k
  obtain ⟨V, hfd, hirr, hk, hdim⟩ := Oriented.exists_isIrreducible_hasLowestWeight hδ k
  refine ⟨V, hfd, hirr, hk, fun n => (hdim (n + k) (Nat.le_add_left k n)).trans ?_⟩
  rw [Nat.add_sub_cancel, mul_add]

/-- At loop value three and weight one the dimensions begin `1, 4, 15`. -/
theorem exists_irreducible_unshaded_one :
    ∃ V : UnshadedRep.{0} 3, V.IsIrreducible ∧ V.HasLowestWeight 1 ∧
      Module.finrank ℂ (V.space 1) = 1 ∧ Module.finrank ℂ (V.space 2) = 4 ∧
        Module.finrank ℂ (V.space 3) = 15 := by
  obtain ⟨V, -, hirr, hk, hdim⟩ := exists_irreducible_unshaded 3 (by norm_num) 1
  exact ⟨V, hirr, hk, (hdim 0).trans (by decide), (hdim 1).trans (by decide),
    (hdim 2).trans (by decide)⟩

/-- A cup between the marked points of `[1]` is shaded over `0⁺`. -/
theorem isShaded_cup : Diagram.IsShaded (.empty false) (.marked 1) cup := by
  refine ⟨fun a => (a.2 : Fin 0).elim0, fun _ i j _ hj => ?_⟩
  have hj' : j % 2 = 0 := by
    by_contra hodd
    refine hj (Point.shift (j - 1) ((0, 0) : Point 2)) (Point.shift j ((0, 0) : Point 2)) ?_ ?_
    · have e : ∀ x : Point 2, x.pos % 2 = 0 → cup.arc (Sum.inr x) = Sum.inr (x.shift 1) := by
        rintro ⟨q, r⟩ h
        fin_cases r
        · refine congrArg Sum.inr (Point.pos_injective ?_)
          rw [Point.pos_shift]
          simp [Point.pos]
        · simp [Point.pos] at h
      have h0 : (Point.shift (j - 1) ((0, 0) : Point 2)).pos % 2 = 0 := by
        rw [Point.pos_shift]; simp [Point.pos]; omega
      refine (e _ h0).trans (congrArg Sum.inr ?_)
      rw [Point.shift_shift, sub_add_cancel]; rfl
    · constructor <;> (erw [Point.pos_shift]; simp [Point.pos])
  simp [ShadedObj.gapShade, hj', cup]

/-- A negative loop value leaves no vector at `0⁺` either. -/
theorem shaded_subsingleton_of_negative :
    ∀ V : ShadedRep.{0} (-1), Subsingleton ((beta% ((fun {α : Type 1} {a b : α} (_ : a = b) => b)
      (HilbertRep.space.eq_def ShadedObj ShadedObj.size _ _ V) : ShadedObj → Type))
        (.empty false)) := by
  intro V
  let B : ShadedDiagram (.empty false) (.marked 1) := ⟨cup, isShaded_cup⟩
  refine subsingleton_of_forall_eq (0 : V.space (.empty false))
    fun v : V.space (.empty false) => ?_
  have e : cup.adjoint.comp cup = Diagram.id 0 :=
    Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) (by decide)
  have h := shaded_map_map_of_one_circle (-1) V ⟨cup.adjoint, B.2.adjoint⟩ B v (by decide) e
  have i := V.inner_map B B.2.adjoint v (V.map B v)
  erw [h] at i
  rw [inner_smul_right] at i
  have n := congrArg Complex.re i
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at n
  norm_num [← Complex.ofReal_pow] at n
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg v, sq_nonneg (‖V.map B v‖)])

/-- In a diagram from no point to two points the two are joined. -/
theorem wind_of_zero_two (D : Diagram 0 2) (i : Fin 2) :
    (Winding.wind D (Sum.inr i)).1 = Sum.inr (Equiv.swap 0 1 i) := by
  rcases hD : D.arc (Sum.inr (0, i)) with a | ⟨c, j⟩
  · exact a.2.elim0
  have hj : j ≠ i := by
    rintro rfl
    have h1 := D.arc_translate c (Sum.inr (0, j))
    rw [hD, show Boundary.translate c (Sum.inr (0, j) : Boundary 0 2) = Sum.inr (c, j) by
      simp [Boundary.translate, Point.translate], ← hD, D.arc_arc] at h1
    rw [hD] at h1
    have h2 : (0 : ℤ) = c + c := congrArg Prod.fst (Sum.inr_injective h1)
    exact D.arc_ne _ (hD.trans (by rw [show c = 0 by omega]))
  have hw : (Winding.wind D (Sum.inr i)).1 = Sum.inr j := by
    simp [Winding.wind, Winding.lift, Winding.split, hD]
  rw [hw]
  fin_cases i <;> fin_cases j <;> simp_all

/-- The Temperley–Lieb planar algebra at loop value three without shading, as the weight zero
module: it is generated by a unit vector at the empty circle, a curve around the hole counts as
one bounding a disc, the inner product counts all closed curves, and the first spaces are lines:
the hole cannot be seen. -/
theorem exists_trivialModule_unshaded :
    ∃ (V : UnshadedRep.{0} ((3 : ℕ) : ℝ)) (ξ : V.space 0),
      V.IsIrreducible ∧ V.IsFiniteDimensional ∧ V.HasLowestWeight 0 ∧ ξ ≠ 0 ∧
      V.map (x := 0) (y := 0) ⟨Diagram.concentric 1, trivial⟩ ξ = (3 : ℂ) • ξ ∧
      (∀ m (D D' : {_D : Diagram (unshadedSize 0) (unshadedSize m) // True}),
        inner ℂ (V.map D ξ) (V.map D' ξ) =
          ((3 : ℕ) : ℂ) ^ (D.1.adjoint.circles D'.1 + (D.1.adjoint.comp D'.1).loops)) ∧
      Module.finrank ℂ (V.space 0) = 1 ∧ Module.finrank ℂ (V.space 1) = 1 := by
  classical
  let U : UnshadedRep.{0} ((3 : ℕ) : ℝ) := spinRep unshadedSize _ 3
  let w : EuclideanSpace ℂ (Fin 0 → Fin 3) := EuclideanSpace.single (fun _ => 0) (1 : ℂ)
  let ξ : U.space 0 := w
  have hw : w ≠ 0 := by simp [w]
  have hU : U.IsFiniteDimensional := fun x =>
    inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Fin (2 * x) → Fin 3)))
  have hscal : ∀ G : {_D : Diagram (unshadedSize 0) (unshadedSize 0) // True},
      U.map G ξ = ((3 : ℕ) : ℂ) ^ G.1.loops • ξ := by
    suffices h : ∀ G : Diagram 0 0,
        Matrix.toEuclideanLin (spinMatrix 3 G) w = ((3 : ℕ) : ℂ) ^ G.loops • w from fun G => h G.1
    intro G
    have hM : spinMatrix 3 G = ((3 : ℕ) : ℂ) ^ G.loops •
        (1 : Matrix (Fin 0 → Fin 3) (Fin 0 → Fin 3) ℂ) := by
      ext g f
      obtain rfl : g = f := Subsingleton.elim g f
      have h : Keeps (Winding.wind G) (Sum.elim g g) := by
        rintro (x | x) <;> exact x.elim0
      refine (if_pos h).trans ?_
      simp [Matrix.smul_apply]
    rw [hM, map_smul, LinearMap.smul_apply]
    exact congrArg (_ • ·) (by simp [w])
  -- the vector of a cup, wherever the hole lies
  let u : EuclideanSpace ℂ (Fin 2 → Fin 3) :=
    Matrix.toEuclideanLin (spinMatrix 3 cup) w
  have hcup : ∀ D : Diagram 0 2,
      Matrix.toEuclideanLin (spinMatrix 3 D) w = ((3 : ℕ) : ℂ) ^ D.loops • u := by
    intro D
    have hM : spinMatrix 3 D = ((3 : ℕ) : ℂ) ^ D.loops • spinMatrix 3 cup := by
      ext g f
      have hk : ∀ E : Diagram 0 2, Keeps (Winding.wind E) (Sum.elim f g) ↔ g 0 = g 1 := by
        intro E
        constructor
        · intro h
          have := h (Sum.inr 1)
          rwa [wind_of_zero_two, Equiv.swap_apply_right] at this
        · rintro h (x | i)
          · exact x.elim0
          · rw [wind_of_zero_two]
            fin_cases i <;> simp [h]
      simp [spinMatrix, hk, Matrix.smul_apply, show cup.loops = 0 from rfl]
    rw [hM, map_smul, LinearMap.smul_apply]
  let V := cyclicRep (fun _ _ => trivial) U hU ξ
  have hξ : ξ ∈ cyclicSpace U ξ 0 := self_mem_cyclicSpace U trivial
  refine ⟨V, ⟨ξ, hξ⟩,
    isIrreducible_cyclicRep _ U hU trivial (fun _ => trivial) hw
      fun D => Submodule.mem_span_singleton.2 ⟨_, (hscal D).symm⟩,
    isFiniteDimensional_cyclicRep _ U hU ξ,
    hasLowestWeight_cyclicRep _ U hU trivial hw rfl fun y hy => absurd hy (Nat.not_lt_zero _),
    fun h => hw (congrArg Subtype.val h), Subtype.ext ((hscal _).trans ?_), fun m D D' => ?_,
    ?_, ?_⟩
  · show ((3 : ℕ) : ℂ) ^ 1 • ξ = (3 : ℂ) • ξ
    norm_num
  · show inner ℂ (U.map D ξ) (U.map D' ξ) = _
    have h : U.map ⟨D.1.adjoint, trivial⟩ (U.map D' ξ) =
        (((3 : ℕ) : ℝ) : ℂ) ^ D.1.adjoint.circles D'.1 •
          U.map ⟨D.1.adjoint.comp D'.1, trivial⟩ ξ :=
      DFunLike.congr_fun (U.map_comp ⟨D.1.adjoint, trivial⟩ D' trivial) ξ
    rw [U.inner_map D trivial, h, hscal, smul_smul, inner_smul_right, pow_add,
      Complex.ofReal_natCast]
    have h1 : inner ℂ ξ ξ = (1 : ℂ) := by
      show inner ℂ w w = (1 : ℂ)
      simp [w]
    rw [h1, mul_one]
  · refine finrank_eq_one (⟨ξ, hξ⟩ : cyclicSpace U ξ 0) (fun h => hw (congrArg Subtype.val h))
      fun v => ?_
    have hle : cyclicSpace U ξ 0 ≤ ℂ ∙ ξ := Submodule.span_le.2 fun _ ⟨D, hD⟩ =>
      hD ▸ Submodule.mem_span_singleton.2 ⟨_, (hscal D).symm⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle v.2)
    exact ⟨a, Subtype.ext ha⟩
  · have hu : u ∈ cyclicSpace U ξ 1 :=
      Submodule.subset_span
        ⟨(⟨cup, trivial⟩ : {_D : Diagram (unshadedSize 0) (unshadedSize 1) // True}), rfl⟩
    have hu0 : u ≠ 0 := by
      intro h
      have h' := congrArg (fun v : EuclideanSpace ℂ (Fin 2 → Fin 3) => v.ofLp fun _ => 0) h
      have hk : Keeps (Winding.wind cup) (fun _ : Fin 0 ⊕ Fin 2 => (0 : Fin 3)) :=
        fun _ => rfl
      simp [u, w, Matrix.toLpLin_apply, spinMatrix, hk] at h'
    refine finrank_eq_one (⟨u, hu⟩ : cyclicSpace U ξ 1) (fun h => hu0 (congrArg Subtype.val h))
      fun v => ?_
    have hle : cyclicSpace U ξ 1 ≤ ℂ ∙ (show U.space 1 from u) :=
      Submodule.span_le.2 fun _ ⟨D, hD⟩ => hD ▸ Submodule.mem_span_singleton.2 ⟨_, (hcup D.1).symm⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle v.2)
    exact ⟨a, Subtype.ext ha⟩

/-! ### The tangles `F_i` in a shaded representation -/

section Turnbacks

open Diagram Gluing

variable {δ : ℝ} (V : ShadedRep.{u} δ) (k : ℕ+)

/-- The operator of the cap at `i`. -/
noncomputable def capMap (i : ℤ) : V.space (.marked (k + 1)) →L[ℂ] V.space (.marked k) :=
  V.map (ShadedDiagram.cap k i)

/-- The operator of the cup at `i`. -/
noncomputable def cupMap (i : ℤ) : V.space (.marked k) →L[ℂ] V.space (.marked (k + 1)) :=
  V.map ⟨(ShadedDiagram.cap k i).1.adjoint, (ShadedDiagram.cap k i).2.adjoint⟩

/-- The operator of `F_i` on `[k + 1]`: a cap followed by its reflection. -/
noncomputable def efMap (i : ℤ) : V.space (.marked (k + 1)) →L[ℂ] V.space (.marked (k + 1)) :=
  (cupMap V k i).comp (capMap V k i)

/-- Neighbouring caps meet in through strings alone. -/
theorem throughCount_cap_next {n : ℕ} (hn : 1 ≤ n) (i : ℤ) :
    ((capAt n i).comp (capAt n (i + 1)).adjoint).throughCount = n := by
  refine (throughCount_eq_iff _).2 fun v => ?_
  obtain ⟨u, hu2, hu⟩ := exists_capAt_arc_inr (i + 1) v
  have hs : start (capAt n i) (capAt n (i + 1)).adjoint (Sum.inl v) = Sum.inr (u, true) := by
    simp [start, Diagram.adjoint, hu]
  have key : ∃ m t, walk (capAt n i) (capAt n (i + 1)).adjoint m (Sum.inr (u, true)) =
      Sum.inl (Sum.inr t) := by
    have exit : ∀ u' : Point (n + 2), 2 ≤ capPlace i u' → ∃ t,
        step (capAt n i) (capAt n (i + 1)).adjoint (u', true) = Sum.inl (Sum.inr t) :=
      fun u' h => by
      obtain ⟨t, ht⟩ := capAt_arc_of_two_le h
      exact ⟨t, by simp [step, ht]⟩
    have next' : ∀ u' : Point (n + 2), capPlace (i + 1) (u'.shift 1) = capPlace i u' := fun u' => by
      simp only [capPlace, Point.pos_shift]; ring_nf
    rcases capPlace_cases i u with h | h | h
    · obtain ⟨t, ht⟩ := exit ((u.shift 1).shift 1) (by
        simp only [capPlace, Point.pos_shift] at h ⊢
        rw [show u.pos + 1 + 1 - i = u.pos - i + 2 by ring, Int.add_emod, h, zero_add,
          Int.emod_emod, Int.emod_eq_of_lt (by omega) (by omega)])
      refine ⟨3, t, ?_⟩
      rw [Gluing.walk_succ', (step_true_curve i (i + 1)).1 h, Gluing.walk_succ',
        (step_false_curve i (i + 1)).1 ((next' u).trans h), Gluing.walk_succ', ht,
        Gluing.walk_zero]
    · exfalso
      have h' := next' (u.shift (-1))
      rw [Point.shift_shift, neg_add_cancel, Point.shift_zero] at h'
      simp only [capPlace, Point.pos_shift] at h h' hu2
      rw [h', show u.pos + -1 - i = u.pos - i - 1 by ring, Int.sub_emod, h,
        Int.emod_eq_of_lt (a := 1) (by omega) (by omega), sub_self, Int.zero_emod] at hu2
      omega
    · obtain ⟨t, ht⟩ := exit u h
      exact ⟨1, t, by rw [Gluing.walk_succ', ht, Gluing.walk_zero]⟩
  obtain ⟨m, t, ht⟩ := key
  rw [show ((capAt n i).comp (capAt n (i + 1)).adjoint).arc (Sum.inl v) = Sum.inr t from
    (eq_arc_of_walk (hs ▸ ht)).symm]
  rfl

/-- A product along neighbouring caps and back is the identity, with nothing erased. -/
theorem capMap_cupMap_next (i : ℤ) :
    ((capMap V k i).comp (cupMap V k (i + 1))).comp ((capMap V k (i + 1)).comp (cupMap V k i)) =
        ContinuousLinearMap.id ℂ _ ∧
      ((capMap V k (i + 1)).comp (cupMap V k i)).comp ((capMap V k i).comp (cupMap V k (i + 1))) =
        ContinuousLinearMap.id ℂ _ := by
  have hn : 1 ≤ 2 * (k : ℕ) := by have := k.pos; omega
  set C := ShadedDiagram.cap k i
  set C' := ShadedDiagram.cap k (i + 1)
  let G : ShadedDiagram (.marked k) (.marked k) :=
    ⟨C.1.comp C'.1.adjoint, C.2.comp C'.2.adjoint⟩
  let G' : ShadedDiagram (.marked k) (.marked k) :=
    ⟨C'.1.comp C.1.adjoint, C'.2.comp C.2.adjoint⟩
  have hnd : ∀ a b : ℤ, a - b = 1 ∨ a - b = -1 → ¬ ((2 * (k : ℕ) + 2 : ℕ) : ℤ) ∣ a - b := by
    intro a b h hd
    have := Int.natAbs_dvd_natAbs.2 hd
    rcases h with h | h <;> rw [h] at this <;> simp at this <;> omega
  have hG : (capMap V k i).comp (cupMap V k (i + 1)) = V.map G :=
    V.map_comp_map rfl (circles_capAt i (i + 1) hn (hnd _ _ (Or.inr (by ring))))
  have hG' : (capMap V k (i + 1)).comp (cupMap V k i) = V.map G' :=
    V.map_comp_map rfl (circles_capAt (i + 1) i hn (hnd _ _ (Or.inl (by ring))))
  obtain ⟨c, hc⟩ := exists_eq_rotation G.1 (show 0 < 2 * (k : ℕ) by omega)
    (throughCount_cap_next hn i)
  have hc' : G'.1 = rotation _ (-c) := by
    show C'.1.comp C.1.adjoint = _
    have h := congrArg Diagram.adjoint (show C.1.comp C'.1.adjoint = rotation _ c from hc)
    rw [Diagram.adjoint_comp, Diagram.adjoint_adjoint,
      (DiagramSanity.adjoint_rotation _ _).1] at h
    exact h
  have hkey : ∀ (A B : ShadedDiagram (.marked k) (.marked k)) (a : ℤ),
      A.1 = rotation _ a → B.1 = rotation _ (-a) →
      (V.map A).comp (V.map B) = ContinuousLinearMap.id ℂ _ := by
    intro A B a hA hB
    rw [← V.map_id (.marked k) (isShaded_id _)]
    refine V.map_comp_map ?_ ?_
    · show A.1.comp B.1 = Diagram.id _
      rw [hA, hB, (rotation_comp_rotation _ _).1, add_neg_cancel, rotation_zero]
    · rw [hA, hB]
      exact (rotation_comp_rotation _ _).2
  exact ⟨by rw [hG, hG']; exact hkey G G' c hc hc',
    by rw [hG, hG']; exact hkey G' G (-c) hc' (by rw [neg_neg]; exact hc)⟩

/-- `F_i F_{i±1} F_i = F_i` as operators. -/
theorem efMap_neighbours (i : ℤ) :
    (efMap V k i).comp ((efMap V k (i + 1)).comp (efMap V k i)) = efMap V k i ∧
      (efMap V k (i + 1)).comp ((efMap V k i).comp (efMap V k (i + 1))) = efMap V k (i + 1) := by
  obtain ⟨h, h'⟩ := capMap_cupMap_next V k i
  constructor
  · ext v
    exact congrArg (cupMap V k i) (DFunLike.congr_fun h (capMap V k i v))
  · ext v
    exact congrArg (cupMap V k (i + 1)) (DFunLike.congr_fun h' (capMap V k (i + 1) v))

/-- The remark after Jones's definition: the spaces `F_i H` have one dimension for all `i`. -/
theorem nonempty_range_efMap_equiv :
    ∀ {δ : ℝ} (V : ShadedRep.{u} δ) (k : ℕ+) (i j : ℤ),
      Nonempty ((efMap V k i).range ≃ₗ[ℂ] (efMap V k j).range) := by
  intro δ V k
  have hstep : ∀ i, Nonempty ((efMap V k i).range ≃ₗ[ℂ] (efMap V k (i + 1)).range) := by
    intro i
    obtain ⟨h, h'⟩ := efMap_neighbours V k i
    refine ⟨{ toFun := fun v => ⟨efMap V k (i + 1) v.1, ⟨v.1, rfl⟩⟩
              invFun := fun v => ⟨efMap V k i v.1, ⟨v.1, rfl⟩⟩
              map_add' := fun a b => Subtype.ext (map_add (efMap V k (i + 1)) a.1 b.1)
              map_smul' := fun a b => Subtype.ext (map_smul (efMap V k (i + 1)) a b.1)
              left_inv := ?_
              right_inv := ?_ }⟩
    · rintro ⟨_, a, rfl⟩
      exact Subtype.ext (DFunLike.congr_fun h a)
    · rintro ⟨_, a, rfl⟩
      exact Subtype.ext (DFunLike.congr_fun h' a)
  have h0 : ∀ j, Nonempty ((efMap V k 0).range ≃ₗ[ℂ] (efMap V k j).range) := by
    intro j
    induction j using Int.induction_on with
    | zero => exact ⟨LinearEquiv.refl ℂ _⟩
    | succ j ih => exact ⟨ih.some.trans (hstep _).some⟩
    | pred j ih =>
      have e := (hstep (-(j : ℤ) - 1)).some
      rw [sub_add_cancel] at e
      exact ⟨ih.some.trans e.symm⟩
  exact fun i j => ⟨(h0 i).some.symm.trans (h0 j).some⟩

/-- Jones's lemma 4.2.10: for `δ > 2` an irreducible representation of lowest weight `k` has
lines for all `F_i H` at `H = [k + 1]`, whose dimension is then the number of its points. -/
theorem finrank_range_efMap :
    ∀ {δ : ℝ} (V : ShadedRep.{u} δ) (k : ℕ+), 2 < δ → V.IsFiniteDimensional → V.IsIrreducible →
      V.HasLowestWeight k →
        (∀ i, Module.finrank ℂ (efMap V k i).range = 1) ∧
        Module.finrank ℂ (V.space (.marked (k + 1))) = 2 * ((k : ℕ) + 1) := by
  intro δ V k hδ hfin hV hk
  refine ⟨fun i => ?_, HilbertRep.finrank_succ_lowestWeight (fun E D => E.2.comp D.2)
    (fun D => D.2.adjoint) hδ hfin hV hk⟩
  rw [(nonempty_range_efMap_equiv V k i 0).some.finrank_eq]
  obtain ⟨-, ω, hω, hρ⟩ := HilbertRep.exists_omega (fun E D => E.2.comp D.2) (fun D => D.2.adjoint)
    hV hk
  have := HilbertRep.nontrivial_marked hk
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : V.space (.marked k))
  have hline : ∀ v : V.space (.marked k), v ∈ ℂ ∙ ξ := fun v => by
    refine (Submodule.span_le.2 ?_ : _ ≤ ℂ ∙ ξ)
      ((HilbertRep.span_map_eq_top hfin hV hξ (.marked k)).ge (Submodule.mem_top (x := v)))
    rintro _ ⟨G, rfl⟩
    obtain ⟨c, hc, -⟩ := HilbertRep.exists_scalar_marked hk hω hρ G
    exact Submodule.mem_span_singleton.2 ⟨c, by simp [hc]⟩
  set b : V.space (.marked (k + 1)) := cupMap V k 0 ξ with hb
  have hb0 : b ≠ 0 := by
    have := (HilbertRep.linearIndependent_capVector hk hω hρ hδ hξ).ne_zero
      (0 : Fin (2 * (k : ℕ) + 2))
    simpa [HilbertRep.capVector, cupMap, b] using this
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.1 (hline (capMap V k 0 b))
  have hμ0 : μ ≠ 0 := fun h => hb0 (inner_self_eq_zero (𝕜 := ℂ).1 (by
    show ⟪cupMap V k 0 ξ, b⟫_ℂ = 0
    rw [← inner_conj_symm, show ⟪b, cupMap V k 0 ξ⟫_ℂ = ⟪capMap V k 0 b, ξ⟫_ℂ from
      (V.inner_map (ShadedDiagram.cap k 0) (ShadedDiagram.cap k 0).2.adjoint b ξ).symm,
      ← hμ, h, zero_smul, inner_zero_left, map_zero]))
  have hmem : b ∈ (efMap V k 0).range := ⟨μ⁻¹ • b, by
    show cupMap V k 0 (capMap V k 0 (μ⁻¹ • b)) = b
    rw [map_smul, ← hμ, smul_smul, inv_mul_cancel₀ hμ0, one_smul]⟩
  refine finrank_eq_one (⟨b, hmem⟩ : (efMap V k 0).range) (fun h => hb0 (congrArg Subtype.val h)) ?_
  rintro ⟨_, a, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hline (capMap V k 0 a))
  refine ⟨c, Subtype.ext ?_⟩
  show c • cupMap V k 0 ξ = cupMap V k 0 (capMap V k 0 a)
  rw [← hc, map_smul]

end Turnbacks

end AnnularTL.RepresentationSanity
