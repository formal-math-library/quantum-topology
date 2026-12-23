import Canon.Topology.Knot.FiniteType.Vassiliev
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination


namespace PrintQuotient

open LinearChordDiagram

universe u


noncomputable def linFourTerm (R : Type u) [CommRing R] : Submodule R (LinearChordDiagram →₀ R) :=
  Submodule.span R {x | ∃ A₁ A₂ A₃ A₄ : LinearChordDiagram, IsFourTerm A₁ A₂ A₃ A₄ ∧
    x = Finsupp.single A₂ 1 + Finsupp.single A₄ 1 - Finsupp.single A₁ 1 - Finsupp.single A₃ 1}

noncomputable abbrev circFourTerm (R : Type u) [CommRing R] : Submodule R (ChordDiagram →₀ R) :=
  Submodule.span R {x : ChordDiagram →₀ R | ∃ A₁ A₂ A₃ A₄ : LinearChordDiagram,
    IsFourTerm A₁ A₂ A₃ A₄ ∧
    x = Finsupp.single (ChordDiagram.mk A₂) 1 + Finsupp.single (ChordDiagram.mk A₄) 1 -
      Finsupp.single (ChordDiagram.mk A₁) 1 - Finsupp.single (ChordDiagram.mk A₃) 1}


def FourTermConcatLeft : Prop :=
  ∀ X A₁ A₂ A₃ A₄ : LinearChordDiagram, IsFourTerm A₁ A₂ A₃ A₄ →
    IsFourTerm (X.concat A₁) (X.concat A₂) (X.concat A₃) (X.concat A₄)

def FourTermConcatRight : Prop :=
  ∀ Y A₁ A₂ A₃ A₄ : LinearChordDiagram, IsFourTerm A₁ A₂ A₃ A₄ →
    IsFourTerm (A₁.concat Y) (A₂.concat Y) (A₃.concat Y) (A₄.concat Y)

def SlideRotation : Prop := ∀ (R : Type u) [CommRing R] (D E Y : LinearChordDiagram),
  IsCutShift D E → Finsupp.single (D.concat Y) (1 : R) - Finsupp.single (E.concat Y) 1 ∈
    linFourTerm R

def SlideRotationZero : Prop := ∀ (R : Type u) [CommRing R] (D E : LinearChordDiagram),
  IsCutShift D E → Finsupp.single D (1 : R) - Finsupp.single E 1 ∈ linFourTerm R


theorem empty_concat' (D : LinearChordDiagram) : empty.concat D = D := by
  ext i
  · simp [concat, empty]
  · simp [concat, empty]

theorem concat_empty' (D : LinearChordDiagram) : D.concat empty = D := by
  ext i
  · simp [concat, empty]
  · simp only [concat]
    split_ifs with h
    · rfl
    · have := (D.pair_eq_self i).2 (by omega)
      rw [this]
      simp only [empty, id]
      omega


section Assembly

variable (R : Type u) [CommRing R]

noncomputable def leftMul (D : LinearChordDiagram) :
    (LinearChordDiagram →₀ R) →ₗ[R] (LinearChordDiagram →₀ R) :=
  Finsupp.lmapDomain R R (D.concat ·)

theorem leftMul_single (D X : LinearChordDiagram) (r : R) :
    leftMul R D (Finsupp.single X r) = Finsupp.single (D.concat X) r :=
  Finsupp.mapDomain_single

theorem linFourTerm_le_comap (hL : FourTermConcatLeft) (D : LinearChordDiagram) :
    linFourTerm R ≤ (linFourTerm R).comap (leftMul R D) := by
  rw [linFourTerm, Submodule.span_le]
  rintro x ⟨A₁, A₂, A₃, A₄, hA, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_add, leftMul_single]
  exact Submodule.subset_span ⟨_, _, _, _, hL D _ _ _ _ hA, rfl⟩

abbrev LinQ : Type u := (LinearChordDiagram →₀ R) ⧸ linFourTerm R

noncomputable def leftMulQ (hL : FourTermConcatLeft) (D : LinearChordDiagram) :
    Module.End R (LinQ R) :=
  (linFourTerm R).mapQ (linFourTerm R) (leftMul R D) (linFourTerm_le_comap R hL D)

theorem leftMulQ_mk (hL : FourTermConcatLeft) (D X : LinearChordDiagram) :
    leftMulQ R hL D (Submodule.Quotient.mk (Finsupp.single X 1)) =
      Submodule.Quotient.mk (Finsupp.single (D.concat X) 1) := by
  rw [leftMulQ, Submodule.mapQ_apply, leftMul_single]

theorem endQ_ext {f g : Module.End R (LinQ R)}
    (h : ∀ X : LinearChordDiagram, f (Submodule.Quotient.mk (Finsupp.single X 1)) =
      g (Submodule.Quotient.mk (Finsupp.single X 1))) : f = g := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext'
  intro X
  apply LinearMap.ext_ring
  exact h X

noncomputable def act (hL : FourTermConcatLeft) :
    MonoidAlgebra R LinearChordDiagram →ₐ[R] Module.End R (LinQ R) :=
  MonoidAlgebra.lift R _ LinearChordDiagram
    { toFun := leftMulQ R hL
      map_one' := endQ_ext R fun X => by
        rw [one_def, leftMulQ_mk, Module.End.one_apply, empty_concat']
      map_mul' := fun D E => endQ_ext R fun X => by
        rw [mul_def, Module.End.mul_apply, leftMulQ_mk, leftMulQ_mk, leftMulQ_mk]
        exact congrArg (fun G => Submodule.Quotient.mk (Finsupp.single G 1)) (mul_assoc D E X) }

theorem act_of (hL : FourTermConcatLeft) (D : LinearChordDiagram) :
    act R hL (MonoidAlgebra.of R _ D) = leftMulQ R hL D :=
  MonoidAlgebra.lift_of _ _

theorem act_rel (hL : FourTermConcatLeft) (hR : FourTermConcatRight)
    (hS : SlideRotation.{u}) ⦃x y : MonoidAlgebra R LinearChordDiagram⦄
    (h : circleRel R x y) : act R hL x = act R hL y := by
  rcases h with h | ⟨D, E, h, rfl, rfl⟩
  · obtain ⟨h⟩ := h
    rename_i A₁ A₂ A₃ A₄
    apply endQ_ext
    intro X
    rw [map_add, map_add, act_of, act_of, act_of, act_of, LinearMap.add_apply,
      LinearMap.add_apply, leftMulQ_mk, leftMulQ_mk, leftMulQ_mk, leftMulQ_mk,
      ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    have hm : Finsupp.single (A₂.concat X) (1 : R) + Finsupp.single (A₄.concat X) 1 -
        Finsupp.single (A₁.concat X) 1 - Finsupp.single (A₃.concat X) 1 ∈ linFourTerm R :=
      Submodule.subset_span ⟨_, _, _, _, hR X _ _ _ _ h, rfl⟩
    convert hm using 1
    abel
  · apply endQ_ext
    intro X
    rw [act_of, act_of, leftMulQ_mk, leftMulQ_mk, Submodule.Quotient.eq]
    exact hS R _ _ X h

noncomputable def actBar (hL : FourTermConcatLeft)
    (hR : FourTermConcatRight) (hS : SlideRotation.{u}) :
    ChordDiagramAlgebra R →ₐ[R] Module.End R (LinQ R) :=
  RingQuot.liftAlgHom R ⟨act R hL, act_rel R hL hR hS⟩

noncomputable def classOf : ChordDiagram → ChordDiagramAlgebra R :=
  Quot.lift (fun D => RingQuot.mkAlgHom R (circleRel R) (MonoidAlgebra.of R LinearChordDiagram D))
    (fun _ _ h => RingQuot.mkAlgHom_rel R (circleRel.rotate h))

noncomputable def printMap : ((ChordDiagram →₀ R) ⧸ circFourTerm R) →ₗ[R] ChordDiagramAlgebra R :=
  (circFourTerm R).liftQ (Finsupp.linearCombination R (classOf R)) (by
    rw [Submodule.span_le]
    rintro x ⟨A₁, A₂, A₃, A₄, hA, rfl⟩
    have h4 := RingQuot.mkAlgHom_rel R
      (circleRel.fourTerm (R := R) hA)
    simp only [map_add] at h4
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
      Finsupp.linearCombination_single, one_smul]
    change RingQuot.mkAlgHom R (circleRel R) (MonoidAlgebra.of R LinearChordDiagram A₂) +
        RingQuot.mkAlgHom R (circleRel R) (MonoidAlgebra.of R LinearChordDiagram A₄) -
        RingQuot.mkAlgHom R (circleRel R) (MonoidAlgebra.of R LinearChordDiagram A₁) -
        RingQuot.mkAlgHom R (circleRel R) (MonoidAlgebra.of R LinearChordDiagram A₃) = 0
    rw [h4]
    abel)

theorem printMap_mk (D : LinearChordDiagram) :
    printMap R (Submodule.Quotient.mk (Finsupp.single (ChordDiagram.mk D) 1)) =
      RingQuot.mkAlgHom R (circleRel R) (MonoidAlgebra.of R LinearChordDiagram D) := by
  rw [printMap, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
  rfl

noncomputable def descend : LinQ R →ₗ[R] ((ChordDiagram →₀ R) ⧸ circFourTerm R) :=
  (linFourTerm R).liftQ ((circFourTerm R).mkQ ∘ₗ Finsupp.lmapDomain R R ChordDiagram.mk) (by
    rw [linFourTerm, Submodule.span_le]
    rintro x ⟨A₁, A₂, A₃, A₄, hA, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    simp only [map_sub, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact Submodule.subset_span ⟨A₁, A₂, A₃, A₄, hA, rfl⟩)

noncomputable def theta : LinQ R →ₗ[R] ChordDiagramAlgebra R :=
  (linFourTerm R).liftQ (Finsupp.linearCombination R
      fun D => RingQuot.mkAlgHom R (circleRel R) (MonoidAlgebra.of R LinearChordDiagram D)) (by
    rw [linFourTerm, Submodule.span_le]
    rintro x ⟨A₁, A₂, A₃, A₄, hA, rfl⟩
    have h4 := RingQuot.mkAlgHom_rel R
      (circleRel.fourTerm (R := R) hA)
    simp only [map_add] at h4
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
      Finsupp.linearCombination_single, one_smul]
    rw [h4]
    abel)

theorem theta_mk (X : LinearChordDiagram) :
    theta R (Submodule.Quotient.mk (Finsupp.single X 1)) =
      RingQuot.mkAlgHom R (circleRel R) (MonoidAlgebra.of R LinearChordDiagram X) := by
  rw [theta, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

theorem theta_act (hL : FourTermConcatLeft) (a : MonoidAlgebra R LinearChordDiagram)
    (v : LinQ R) :
    theta R (act R hL a v) = RingQuot.mkAlgHom R (circleRel R) a * theta R v := by
  induction a using MonoidAlgebra.induction_on generalizing v with
  | of D =>
    have key : theta R ∘ₗ leftMulQ R hL D =
        LinearMap.mulLeft R (RingQuot.mkAlgHom R (circleRel R) (MonoidAlgebra.of R _ D)) ∘ₗ
          theta R := by
      apply Submodule.linearMap_qext
      apply Finsupp.lhom_ext'
      intro X
      apply LinearMap.ext_ring
      change theta R (leftMulQ R hL D (Submodule.Quotient.mk (Finsupp.single X 1))) =
        _ * theta R (Submodule.Quotient.mk (Finsupp.single X 1))
      rw [leftMulQ_mk, theta_mk, theta_mk, of_concat, map_mul]
      rfl
    rw [act_of]
    exact LinearMap.congr_fun key v
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, add_mul]
  | smul r a ha =>
    rw [map_smul, LinearMap.smul_apply, map_smul, ha, map_smul, smul_mul_assoc]

noncomputable def inverse (hL : FourTermConcatLeft)
    (hR : FourTermConcatRight) (hS : SlideRotation.{u}) :
    ChordDiagramAlgebra R →ₗ[R] ((ChordDiagram →₀ R) ⧸ circFourTerm R) :=
  descend R ∘ₗ LinearMap.applyₗ (Submodule.Quotient.mk (Finsupp.single empty 1) : LinQ R) ∘ₗ
    (actBar R hL hR hS).toLinearMap

theorem inverse_mk (hL : FourTermConcatLeft)
    (hR : FourTermConcatRight) (hS : SlideRotation.{u}) (D : LinearChordDiagram) :
    inverse R hL hR hS (RingQuot.mkAlgHom R (circleRel R)
        (MonoidAlgebra.of R LinearChordDiagram D)) =
      Submodule.Quotient.mk (Finsupp.single (ChordDiagram.mk D) 1) := by
  change descend R (actBar R hL hR hS (RingQuot.mkAlgHom R _
      (MonoidAlgebra.of R LinearChordDiagram D))
    (Submodule.Quotient.mk (Finsupp.single empty 1))) = _
  rw [actBar, RingQuot.liftAlgHom_mkAlgHom_apply, act_of,
    leftMulQ_mk, concat_empty', descend, Submodule.liftQ_apply, LinearMap.comp_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Submodule.mkQ_apply]

theorem printMap_comp_inverse (hL : FourTermConcatLeft)
    (hR : FourTermConcatRight) (hS : SlideRotation.{u}) :
    printMap R ∘ₗ inverse R hL hR hS = LinearMap.id := by
  ext x
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (circleRel R) x
  have hpd' : printMap R ∘ₗ descend R = theta R := by
    apply Submodule.linearMap_qext
    apply Finsupp.lhom_ext'
    intro X
    apply LinearMap.ext_ring
    change printMap R (descend R (Submodule.Quotient.mk (Finsupp.single X 1))) =
      theta R (Submodule.Quotient.mk (Finsupp.single X 1))
    rw [theta_mk, descend, Submodule.liftQ_apply, LinearMap.comp_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Submodule.mkQ_apply, printMap_mk]
  have hpd : ∀ v : LinQ R, printMap R (descend R v) = theta R v :=
    fun v => LinearMap.congr_fun hpd' v
  change printMap R (descend R (actBar R hL hR hS (RingQuot.mkAlgHom R _ a)
    (Submodule.Quotient.mk (Finsupp.single empty 1)))) = _
  rw [hpd, actBar, RingQuot.liftAlgHom_mkAlgHom_apply, theta_act, theta_mk,
    of_empty, map_one, mul_one, LinearMap.id_apply]

theorem inverse_comp_printMap (hL : FourTermConcatLeft)
    (hR : FourTermConcatRight) (hS : SlideRotation.{u}) :
    inverse R hL hR hS ∘ₗ printMap R = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext'
  intro C
  apply LinearMap.ext_ring
  induction C using Quot.ind with
  | mk D =>
    change inverse R hL hR hS (printMap R (Submodule.Quotient.mk
      (Finsupp.single (ChordDiagram.mk D) 1))) = Submodule.Quotient.mk _
    rw [printMap_mk, inverse_mk]
    rfl

noncomputable def printEquivOf (hL : FourTermConcatLeft)
    (hR : FourTermConcatRight) (hS : SlideRotation.{u}) :
    ((ChordDiagram →₀ R) ⧸ circFourTerm R) ≃ₗ[R] ChordDiagramAlgebra R :=
  LinearEquiv.ofLinearMap (printMap R) (inverse R hL hR hS)
    (printMap_comp_inverse R hL hR hS) (inverse_comp_printMap R hL hR hS)

theorem printEquivOf_mk (hL : FourTermConcatLeft)
    (hR : FourTermConcatRight) (hS : SlideRotation.{u}) (D : LinearChordDiagram) :
    printEquivOf R hL hR hS (Submodule.Quotient.mk (Finsupp.single (ChordDiagram.mk D) 1)) =
      RingQuot.mkAlgHom R (circleRel R) (MonoidAlgebra.of R LinearChordDiagram D) := by
  rw [printEquivOf, LinearEquiv.coe_ofLinearMap, printMap_mk]

end Assembly

end PrintQuotient
