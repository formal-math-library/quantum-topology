import Canon.Skein.CharacterVariety.Framed
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace FramedGoodLocusSanity

/-- `u(t) = [[1, t], [0, 1]]`. -/
def unip {R : Type*} [CommRing R] (t : R) : GL (Fin 2) R :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by rw [mul_fin_two, one_fin_two]; simp,
    by rw [mul_fin_two, one_fin_two]; simp⟩

/-- `[[1, 0], [1, 1]]`. -/
def lunip {R : Type*} [CommRing R] : GL (Fin 2) R :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by rw [mul_fin_two, one_fin_two]; simp,
    by rw [mul_fin_two, one_fin_two]; simp⟩

/-- `diag(s, 1)`. -/
def dg {R : Type*} [CommRing R] (s : Rˣ) : GL (Fin 2) R :=
  ⟨!![(s : R), 0; 0, 1], !![((s⁻¹ : Rˣ) : R), 0; 0, 1], by rw [mul_fin_two, one_fin_two]; simp,
    by rw [mul_fin_two, one_fin_two]; simp⟩

/-- `GL₁(k)` is commutative. -/
lemma gl_one_comm {k : Type*} [Field k] (g h : GL (Fin 1) k) : g * h = h * g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
  ring

variable {k : Type*} [Field k] [CharZero k]

/-- `2 ∈ kˣ`. -/
def two : kˣ := Units.mk0 2 two_ne_zero

/-- `D = diag(2, 1)`. -/
def D : GL (Fin 2) k := dg two

/-- The representation `Φ : F₂ → GL₂(k[X])`, `a ↦ D`, `b ↦ u(X)`. -/
def Φ : FreeGroup (Fin 2) →* GL (Fin 2) (Polynomial k) :=
  FreeGroup.lift ![dg (Units.map (Polynomial.C : k →+* Polynomial k).toMonoidHom two),
    unip Polynomial.X]

/-- The family `ρ_t : F₂ → GL₂(k)`, `Φ` at `X = t`: `a ↦ D`, `b ↦ u(t)`. -/
def fam (t : k) : FreeGroup (Fin 2) →* (⊤ : Subgroup (GL (Fin 2) k)) :=
  ((Units.map (Polynomial.evalRingHom t).mapMatrix.toMonoidHom).comp Φ).codRestrict ⊤
    fun _ => Subgroup.mem_top _

lemma fam_apply (t : k) (γ : FreeGroup (Fin 2)) (i j : Fin 2) :
    ((fam t γ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) i j =
      (((Φ (k := k) γ : GL (Fin 2) (Polynomial k)) :
        Matrix (Fin 2) (Fin 2) (Polynomial k)) i j).eval t :=
  rfl

lemma fam_gen (t : k) (a : Fin 2) : (fam t (FreeGroup.of a) : GL (Fin 2) k) = ![D, unip t] a := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [fam_apply]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [Φ, D, dg, unip, two]

lemma conj_fam (t : k) (ht : t ≠ 0) :
    repConj ⟨dg (Units.mk0 t ht), Subgroup.mem_top _⟩ (fam 1) = fam t := by
  refine FreeGroup.ext_hom _ _ fun a => Subtype.ext (Units.ext ?_)
  simp only [repConj_apply, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, fam_gen]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [D, dg, unip, two, Units.inv_mk, ht, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

lemma fam_zero_not_mem_repOrbit : fam (0 : k) ∉ repOrbit (fam (1 : k)) := by
  rintro ⟨g, hg⟩
  have h := DFunLike.congr_fun hg (FreeGroup.of 1)
  have h0 : fam (0 : k) (FreeGroup.of 1) = 1 :=
    Subtype.ext (Units.ext (Matrix.ext fun i j => by
      rw [fam_apply]; fin_cases i <;> fin_cases j <;> simp [Φ, unip]))
  rw [repConj_apply, h0, mul_inv_eq_one, mul_eq_left] at h
  have := congrArg (fun x : (⊤ : Subgroup (GL (Fin 2) k)) =>
    ((x : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) 0 1) h
  simp [fam_gen, unip] at this

lemma poly_along [IsAlgClosed k]
    {f : (FreeGroup (Fin 2) →* (⊤ : Subgroup (GL (Fin 2) k))) → k}
    (hf : f ∈ repCoordinateRing (FreeGroup (Fin 2)) (⊤ : Subgroup (GL (Fin 2) k))) :
    ∃ P : Polynomial k, ∀ t, f (fam t) = P.eval t := by
  unfold repCoordinateRing at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨γ, i, j⟩, rfl⟩ := hx
    exact ⟨((Φ (k := k) γ : GL (Fin 2) (Polynomial k)) : Matrix (Fin 2) (Fin 2) (Polynomial k)) i j,
      fun t => fam_apply t γ i j⟩
  | algebraMap r => exact ⟨Polynomial.C r, fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx; obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun t => by simp [hP, hQ]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx; obtain ⟨Q, hQ⟩ := hy
    exact ⟨P * Q, fun t => by simp [hP, hQ]⟩

lemma not_isPolystableRep_fam_one [IsAlgClosed k] : ¬ IsPolystableRep (fam (1 : k)) := by
  rintro ⟨S, hS, horb⟩
  apply fam_zero_not_mem_repOrbit (k := k)
  rw [horb]
  intro f hf
  obtain ⟨P, hP⟩ := poly_along (hS hf)
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.finite_singleton (0 : k)).infinite_compl.mono fun t ht => by
      have hmem : fam t ∈ repOrbit (fam (1 : k)) :=
        Set.mem_range.2 ⟨⟨dg (Units.mk0 t ht), Subgroup.mem_top _⟩, conj_fam t ht⟩
      rw [horb] at hmem
      show P.eval t = 0
      rw [← hP]; exact hmem f hf)
  rw [hP 0, hP0, Polynomial.eval_zero]

lemma repCentralizer_fam_one [IsAlgClosed k] :
    repCentralizer (fam (1 : k)) = Subgroup.center _ := by
  refine le_antisymm (fun g hg => ?_) (Subgroup.center_le_centralizer _)
  rw [repCentralizer, Subgroup.mem_centralizer_iff] at hg
  have hD := congrArg (fun x : (⊤ : Subgroup (GL (Fin 2) k)) =>
    ((x : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) (hg _ (MonoidHom.mem_range.2 ⟨.of 0, rfl⟩))
  have hU := congrArg (fun x : (⊤ : Subgroup (GL (Fin 2) k)) =>
    ((x : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) (hg _ (MonoidHom.mem_range.2 ⟨.of 1, rfl⟩))
  simp only [Subgroup.coe_mul, Units.val_mul, fam_gen] at hD hU
  set M := ((g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) with hM
  have e01 : 2 * M 0 1 = M 0 1 := by
    simpa [D, dg, two, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hD 0) 1
  have e10 : M 1 0 = M 1 0 * 2 := by
    simpa [D, dg, two, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hD 1) 0
  have eU : M 0 1 + M 1 1 = M 0 0 + M 0 1 := by
    simpa [unip, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 0) 1
  have h01 : M 0 1 = 0 := by linear_combination e01
  have h10 : M 1 0 = 0 := by linear_combination -e10
  have h11 : M 1 1 = M 0 0 := by linear_combination eU
  refine Subgroup.mem_center_iff.2 fun h => Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, ← hM]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, h11] <;> ring

/-- `GL₂(k)` is not commutative: `u(1)` and its transpose do not commute. -/
lemma center_gl_two_ne_top : Subgroup.center (⊤ : Subgroup (GL (Fin 2) k)) ≠ ⊤ := by
  intro h
  have hL : (⟨lunip, Subgroup.mem_top _⟩ : (⊤ : Subgroup (GL (Fin 2) k))) ∈ Subgroup.center _ := by
    rw [h]; exact Subgroup.mem_top _
  have := congrArg (fun x : (⊤ : Subgroup (GL (Fin 2) k)) =>
    ((x : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) 0 0)
    (Subgroup.mem_center_iff.1 hL ⟨unip 1, Subgroup.mem_top _⟩)
  norm_num [unip, lunip, Matrix.mul_apply, Fin.sum_univ_two] at this

omit [CharZero k] in
/-- Test (genus `0`, `1`: `π₁` commutative): for commutative `Γ` and non-commutative `G` the
framed good locus is empty. Catalogue: qt-def-good-locus-of-a-character-variety-2. -/
theorem framedGoodLocus_eq_empty_of_comm [IsAlgClosed k] {n : Type*} [Fintype n] [DecidableEq n]
    (Γ : Type*) [Group Γ] (hΓ : ∀ a b : Γ, a * b = b * a) (G : Subgroup (GL n k))
    (hG : Subgroup.center G ≠ ⊤) : framedGoodLocus Γ G = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ρ hρ => hG (eq_top_iff.2 fun g _ => ?_)
  obtain ⟨-, hc⟩ := hρ
  have hcen : ∀ a, ρ a ∈ Subgroup.center G := fun a => by
    rw [← hc, repCentralizer, Subgroup.mem_centralizer_iff]
    intro h hh
    obtain ⟨b, rfl⟩ := MonoidHom.mem_range.1 hh
    rw [← map_mul, ← map_mul, hΓ]
  rw [← hc, repCentralizer, Subgroup.mem_centralizer_iff]
  intro h hh
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.1 hh
  exact (Subgroup.mem_center_iff.1 (hcen a) g).symm

/-- Test, for `G = GL₂(k)`: the framed good locus of a commutative group (`π₁` of the sphere or
the torus) is empty. Catalogue: qt-def-good-locus-of-a-character-variety-2. -/
theorem framedGoodLocus_gl_two_eq_empty_of_comm [IsAlgClosed k] (Γ : Type*) [Group Γ]
    (hΓ : ∀ a b : Γ, a * b = b * a) :
    framedGoodLocus Γ (⊤ : Subgroup (GL (Fin 2) k)) = ∅ :=
  framedGoodLocus_eq_empty_of_comm Γ hΓ _ center_gl_two_ne_top

omit [CharZero k] in
/-- Degenerate case, `G = GL₁(k)` commutative (a torus): every representation is good, so the
source's emptiness in genus `0`, `1` needs `G` non-commutative.
Catalogue: qt-def-good-locus-of-a-character-variety-2. -/
theorem framedGoodLocus_gl_one [IsAlgClosed k] (Γ : Type*) [Group Γ] :
    framedGoodLocus Γ (⊤ : Subgroup (GL (Fin 1) k)) = Set.univ := by
  have hcomm : ∀ g h : (⊤ : Subgroup (GL (Fin 1) k)), g * h = h * g := fun g h =>
    Subtype.ext (by simp only [Subgroup.coe_mul]; exact gl_one_comm _ _)
  refine Set.eq_univ_of_forall fun ρ =>
    (show IsPolystableRep ρ ∧ repCentralizer ρ = Subgroup.center _ from ⟨?_, ?_⟩)
  · have hconj : ∀ g, repConj g ρ = ρ := fun g => MonoidHom.ext fun γ => by
      rw [repConj_apply, hcomm g, mul_inv_cancel_right]
    refine ⟨Set.range fun γ : Γ =>
      repCoord γ 0 0 - algebraMap k _ (((ρ γ : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) 0 0),
      ?_, ?_⟩
    · rintro _ ⟨γ, rfl⟩
      exact SetLike.mem_coe.2
        (sub_mem (Algebra.subset_adjoin ⟨(γ, 0, 0), rfl⟩) (Subalgebra.algebraMap_mem _ _))
    · ext σ
      simp only [Set.mem_ofPred_eq, Set.forall_mem_range, Pi.sub_apply, sub_eq_zero]
      constructor
      · rintro ⟨g, rfl⟩ γ
        simp [repCoord, hconj]
      · intro h
        refine Set.mem_range.2 ⟨1, ?_⟩
        rw [hconj]
        refine MonoidHom.ext fun γ => Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
        obtain rfl := Subsingleton.elim i 0
        obtain rfl := Subsingleton.elim j 0
        have := h γ
        simp only [repCoord] at this
        simp [this]
  · ext g
    simp only [repCentralizer, Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff]
    exact ⟨fun _ h => hcomm h g, fun _ h _ => hcomm h g⟩

/-- Non-instance: `ρ₁ = (D, u(1)) : F₂ → GL₂(k)` has stabilizer the centre of `GL₂(k)`, but its
orbit is not closed, so it is not in the framed good locus.
Catalogue: qt-def-good-locus-of-a-character-variety-2. -/
theorem fam_one_not_mem_framedGoodLocus [IsAlgClosed k] :
    repCentralizer (fam (1 : k)) = Subgroup.center _ ∧
      fam (1 : k) ∉ framedGoodLocus (FreeGroup (Fin 2)) (⊤ : Subgroup (GL (Fin 2) k)) :=
  ⟨repCentralizer_fam_one, fun h =>
    not_isPolystableRep_fam_one (show IsPolystableRep _ ∧ _ from h).1⟩

/-- Test (genus `0`, `1`): for commutative `Γ` the good locus of `X_{GL₂}(Γ)` is empty, though
`X_{GL₂}(Γ)` is not (it contains `[1]`). Catalogue: qt-def-good-locus-of-a-character-variety-2. -/
theorem goodCharacterLocus_gl_two_eq_empty_of_comm [IsAlgClosed k] (Γ : Type*) [Group Γ]
    (hΓ : ∀ a b : Γ, a * b = b * a) :
    goodCharacterLocus Γ (⊤ : Subgroup (GL (Fin 2) k)) = ∅ := by
  rw [goodCharacterLocus, framedGoodLocus_gl_two_eq_empty_of_comm Γ hΓ, Set.image_empty]

omit [CharZero k] in
/-- Degenerate case, `G = GL₁(k)`: every point `[ρ]` of the character variety is good.
Catalogue: qt-def-good-locus-of-a-character-variety-2. -/
theorem characterVariety_mk_mem_goodCharacterLocus_gl_one [IsAlgClosed k] (Γ : Type*) [Group Γ]
    (ρ : Γ →* (⊤ : Subgroup (GL (Fin 1) k))) :
    characterVariety.ofRep ρ ∈ goodCharacterLocus Γ (⊤ : Subgroup (GL (Fin 1) k)) :=
  ⟨ρ, by rw [framedGoodLocus_gl_one]; trivial, rfl⟩

lemma comm_fundamentalGroup_unit (a b : PathConnectedSpace.FundamentalGroup Unit) :
    a * b = b * a := by
  have : Subsingleton (PathConnectedSpace.FundamentalGroup Unit) :=
    MulOpposite.unop_injective.subsingleton
  exact Subsingleton.elim _ _

/-- Degenerate case, the point (`π₁ = 1`, as for the sphere): `Ch^{fr,good}_{GL₂}(pt) = ∅`.
Catalogue: qt-def-good-locus-of-a-character-variety-2. -/
theorem framedGoodLocusOfSpace_unit [IsAlgClosed k] :
    framedGoodLocusOfSpace (⊤ : Subgroup (GL (Fin 2) k)) Unit = ∅ :=
  framedGoodLocus_gl_two_eq_empty_of_comm _ comm_fundamentalGroup_unit

omit [CharZero k] in
/-- Degenerate case, the point, `G = GL₁(k)`: `Ch^{fr,good}_{GL₁}(pt)` is everything.
Catalogue: qt-def-good-locus-of-a-character-variety-2. -/
theorem framedGoodLocusOfSpace_unit_gl_one [IsAlgClosed k] :
    framedGoodLocusOfSpace (⊤ : Subgroup (GL (Fin 1) k)) Unit = Set.univ :=
  framedGoodLocus_gl_one _

end FramedGoodLocusSanity
