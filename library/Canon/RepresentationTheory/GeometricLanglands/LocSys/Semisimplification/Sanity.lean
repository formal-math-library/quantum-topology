import Canon.RepresentationTheory.GeometricLanglands.LocSys.Semisimplification
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

universe u v

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.SemisimplificationSanity

section General

variable {Γ : Type*} [Groupoid Γ] {G : Type u} [Group G]

/-- The group element labelling a morphism of `pt/M`. -/
def hv {M : Type*} [Group M] {a b : ActionCategory M PUnit.{v + 1}} (f : a ⟶ b) : M := f.val

theorem hv_map {M N : Type*} [Group M] [Group N] (φ : M →* N) {a b : ActionCategory M PUnit.{v + 1}}
    (m : a ⟶ b) :
    hv ((ActionCategory.map φ (fun _ => PUnit.unit) (fun _ _ => rfl)).map m) = φ (hv m) :=
  rfl

theorem hv_push {H : Type u} [Group H] (φ : G →* H) (F : Γ ⥤ ActionCategory G PUnit.{u + 1})
    {x y : Γ}
    (γ : x ⟶ y) : hv ((pushLocalSystem φ F).map γ) = φ (hv (F.map γ)) := rfl

theorem hv_levi {D : ParabolicDatum G} {σ : Γ ⥤ ActionCategory G PUnit.{u + 1}}
    (r : LocalSystemReduction D σ) {x y : Γ} (γ : x ⟶ y) :
    hv (r.leviLocalSystem.map γ) = D.leviQuotient (hv (r.toLocalSystem.map γ)) := rfl

/-- An isomorphism `α : F ≅ F'` of `G`-local systems is a conjugating family,
`α_y F(γ) = F'(γ) α_x`. -/
theorem val_conj {F F' : Γ ⥤ ActionCategory G PUnit.{u + 1}} (α : F ≅ F') {x y : Γ}
    (γ : x ⟶ y) : hv (α.hom.app y) * hv (F.map γ) = hv (F'.map γ) * hv (α.hom.app x) := by
  have h := congrArg Subtype.val (α.hom.naturality γ)
  rw [ActionCategory.comp_val, ActionCategory.comp_val] at h
  exact h

/-- Two `G`-local systems with the same monodromy are isomorphic (by the identity). -/
def isoOfVal {F F' : Γ ⥤ ActionCategory G PUnit.{u + 1}}
    (h : ∀ {x y : Γ} (γ : x ⟶ y), hv (F.map γ) = hv (F'.map γ)) : F ≅ F' :=
  NatIso.ofComponents
    (fun x =>
      { hom := ⟨1, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩
        inv := ⟨1, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩
        hom_inv_id := Subtype.ext (mul_one (1 : G))
        inv_hom_id := Subtype.ext (mul_one (1 : G)) })
    (fun γ => Subtype.ext (show (1 : G) * hv (F.map γ) = hv (F'.map γ) * 1 by
      rw [one_mul, mul_one, h γ]))

/-- The reduction of any `G`-local system to `P = G`. -/
def topReduction (σ : Γ ⥤ ActionCategory G PUnit.{u + 1}) :
    LocalSystemReduction (ParabolicDatum.top G) σ where
  toLocalSystem := pushLocalSystem Subgroup.topEquiv.symm.toMonoidHom σ
  iso := isoOfVal fun _ => rfl

/-- A semi-simple `G`-local system is a semi-simplification of itself. -/
theorem isSemisimplification_self (PS : ParabolicSystem G) (σ : Γ ⥤ ActionCategory G PUnit.{u + 1})
    (h : IsSemisimpleLocalSystem PS σ) : IsSemisimplification PS σ σ :=
  ⟨h, _, PS.top_mem, topReduction σ, topReduction σ, ⟨Iso.refl _⟩⟩

/-- `φ_*` on isomorphisms of local systems. -/
def pushIso {H K : Type u} [Group H] [Group K] (φ : H →* K)
    {F F' : Γ ⥤ ActionCategory H PUnit.{u + 1}} (e : F ≅ F') :
    pushLocalSystem φ F ≅ pushLocalSystem φ F' :=
  Functor.isoWhiskerRight e _

/-- Test, uniqueness part: a semi-simplification of a semi-simple `G`-local system `σ` is
isomorphic to `σ`, for every parabolic system (both reduce to `s_* q_*` of isomorphic Levi local
systems, for the chosen Levi section `s`). -/
theorem nonempty_iso_of_isSemisimplification (PS : ParabolicSystem G)
    {σ σ' : Γ ⥤ ActionCategory G PUnit.{u + 1}} (h : IsSemisimpleLocalSystem PS σ)
    (h' : IsSemisimplification PS σ σ') : Nonempty (σ ≅ σ') := by
  obtain ⟨hs', D, hD, r₁, r₂, ⟨e⟩⟩ := h'
  obtain ⟨e₁⟩ := h D hD r₁
  obtain ⟨e₂⟩ := hs' D hD r₂
  exact ⟨r₁.iso.symm ≪≫
    pushIso D.parabolic.subtype (e₁ ≪≫ pushIso D.leviSection e ≪≫ e₂.symm) ≪≫ r₂.iso⟩

/-- Characterisation: the Levi quotient of a parabolic datum is surjective (split by the chosen
Levi section). -/
theorem ParabolicDatum.leviQuotient_surjective (D : ParabolicDatum G) :
    Function.Surjective D.leviQuotient :=
  fun m => ⟨D.leviSection m, D.leviQuotient_leviSection m⟩

/-- `Maps(Rep(G), H)_𝒞` is closed under isomorphism of local systems (it is a union of images). -/
theorem parabolicInductionLocus_isClosedUnderIsomorphisms
    (cls : Set (Σ D : ParabolicDatum G, Γ ⥤ ActionCategory D.Levi PUnit.{u + 1})) :
    (parabolicInductionLocus cls).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨c, hc, r, hr⟩ => ⟨c, hc, ⟨r.toLocalSystem, r.iso ≪≫ e⟩, hr⟩⟩

end General

section Loop

/-- The groupoid `pt/ℤ` (the fundamental groupoid of a circle, up to equivalence). -/
def LoopGroupoid := ActionCategory (Multiplicative ℤ) PUnit.{u + 1}

instance : Groupoid LoopGroupoid.{u} :=
  inferInstanceAs (Groupoid (ActionCategory (Multiplicative ℤ) PUnit.{u + 1}))

/-- The object of `pt/ℤ`. -/
def pt : LoopGroupoid.{u} := ActionCategory.objEquiv (Multiplicative ℤ) PUnit.{u + 1} PUnit.unit

/-- The generator `1 ∈ ℤ` as a loop at `pt`. -/
def gen : pt.{u} ⟶ pt.{u} := ⟨Multiplicative.ofAdd 1, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩

/-- The integer labelling a morphism of `pt/ℤ`. -/
def lv {x y : LoopGroupoid.{u}} (γ : x ⟶ y) : Multiplicative ℤ :=
  hv (M := Multiplicative ℤ) (a := x) (b := y) γ

theorem lv_gen : lv gen.{u} = Multiplicative.ofAdd 1 := rfl

theorem loop_obj_eq (x y : LoopGroupoid.{u}) : x = y :=
  (ActionCategory.back_coe (M := Multiplicative ℤ) (X := PUnit.{u + 1}) x).symm.trans
    (ActionCategory.back_coe (M := Multiplicative ℤ) (X := PUnit.{u + 1}) y)

variable {G : Type u} [Group G]

/-- The trivial `G`-local system on `pt/ℤ`. -/
def trivialLS (G : Type u) [Group G] : LoopGroupoid.{u} ⥤ ActionCategory G PUnit.{u + 1} :=
  ActionCategory.map (1 : Multiplicative ℤ →* G) (fun _ => PUnit.unit) (fun _ _ => rfl)

theorem hv_trivialLS (M : Type u) [Group M] {x y : LoopGroupoid.{u}} (γ : x ⟶ y) :
    hv ((trivialLS M).map γ) = 1 := rfl

/-- The trivial reduction of the trivial local system to any `P`. -/
def trivialReduction (D : ParabolicDatum G) : LocalSystemReduction D (trivialLS G) where
  toLocalSystem :=
    ActionCategory.map (1 : Multiplicative ℤ →* D.parabolic) (fun _ => PUnit.unit) (fun _ _ => rfl)
  iso := isoOfVal fun _ => rfl

theorem hv_trivialReduction (D : ParabolicDatum G) {x y : LoopGroupoid.{u}} (γ : x ⟶ y) :
    hv ((trivialReduction D).toLocalSystem.map γ) = 1 := rfl

theorem red_val_one {D : ParabolicDatum G} (r : LocalSystemReduction D (trivialLS G))
    {x y : LoopGroupoid.{u}} (γ : x ⟶ y) : hv (r.toLocalSystem.map γ) = 1 := by
  obtain rfl := loop_obj_eq x y
  have key := val_conj r.iso γ
  rw [hv_push, hv_trivialLS, one_mul, mul_eq_left] at key
  exact Subtype.ext key

theorem val_gen_eq_one {M : Type u} [Group M]
    {F F' : LoopGroupoid.{u} ⥤ ActionCategory M PUnit.{u + 1}} (β : F ≅ F')
    (h : hv (F'.map gen) = 1) : hv (F.map gen) = 1 := by
  have key := val_conj β gen
  rw [h, one_mul, mul_eq_left] at key
  exact key

/-- Degenerate: the trivial local system is semi-simple, for every parabolic system. -/
theorem isSemisimple_trivial (PS : ParabolicSystem G) :
    IsSemisimpleLocalSystem PS (trivialLS G) := by
  intro D _ r
  exact ⟨isoOfVal fun γ => by rw [hv_push, hv_levi, red_val_one r γ, map_one, map_one]⟩

end Loop

section GL2

/-- `GL₂(ℚ)`. -/
abbrev GL2 : Type := GL (Fin 2) ℚ

/-- The upper-triangular Borel subgroup `B ⊆ GL₂(ℚ)`. -/
def borel : Subgroup GL2 where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at ha hb ⊢
    rw [ha, hb, mul_zero, zero_mul, add_zero]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [ha]

theorem borel_diag_ne_zero (g : borel) :
    ((g : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 * ((g : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 1 ≠ 0 :=
    by
  have h := (Matrix.GeneralLinearGroup.det (g : GL2)).ne_zero
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
    show ((g : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 from g.2, mul_zero, sub_zero] at h
  exact h

/-- The Levi quotient `B → T = ℚˣ × ℚˣ`, the diagonal entries. -/
def borelLeviQuotient : borel →* ℚˣ × ℚˣ where
  toFun g := (Units.mk0 _ (left_ne_zero_of_mul (borel_diag_ne_zero g)),
    Units.mk0 _ (right_ne_zero_of_mul (borel_diag_ne_zero g)))
  map_one' := Prod.ext (Units.ext (by simp)) (Units.ext (by simp))
  map_mul' a b := by
    have ha : ((a : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := a.2
    have hb : ((b : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := b.2
    refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

theorem borelLeviQuotient_fst (g : borel) :
    ((borelLeviQuotient g).1 : ℚ) = ((g : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 := rfl

theorem borelLeviQuotient_snd (g : borel) :
    ((borelLeviQuotient g).2 : ℚ) = ((g : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 1 := rfl

/-- The diagonal matrix `diag(a, b)`. -/
def diagGL (a b : ℚˣ) : GL2 :=
  ⟨Matrix.diagonal ![(a : ℚ), b], Matrix.diagonal ![((a⁻¹ : ℚˣ) : ℚ), ((b⁻¹ : ℚˣ) : ℚ)],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       fin_cases i <;> simp,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       fin_cases i <;> simp⟩

theorem diagGL_val (a b : ℚˣ) :
    ((diagGL a b : GL2) : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.diagonal ![(a : ℚ), b] := rfl

/-- The Levi splitting `T → B`, `(a, b) ↦ diag(a, b)`. -/
def borelSection : ℚˣ × ℚˣ →* borel where
  toFun p := ⟨diagGL p.1 p.2, show (Matrix.diagonal ![(p.1 : ℚ), p.2]) 1 0 = 0 by simp⟩
  map_one' := Subtype.ext (Units.ext (by
    show Matrix.diagonal ![((1 : ℚˣ) : ℚ), ((1 : ℚˣ) : ℚ)] = 1
    rw [← Matrix.diagonal_one]; congr 1; funext i; fin_cases i <;> simp))
  map_mul' p q := Subtype.ext (Units.ext (by
    show Matrix.diagonal ![((p * q).1 : ℚ), ((p * q).2 : ℚ)] =
      Matrix.diagonal ![(p.1 : ℚ), p.2] * Matrix.diagonal ![(q.1 : ℚ), q.2]
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp))

/-- The upper-triangular Borel `B ⊆ GL₂(ℚ)` as a parabolic datum, with Levi quotient the diagonal
torus `T = ℚˣ × ℚˣ` and the Levi splitting `(a, b) ↦ diag(a, b)` (the standard proper parabolic of
the source's §3.6.13, for `G = GL₂`). -/
def borelDatum : ParabolicDatum GL2 where
  parabolic := borel
  Levi := ℚˣ × ℚˣ
  leviQuotient := borelLeviQuotient
  leviSection := borelSection
  leviQuotient_leviSection p := Prod.ext
    (Units.ext (by
      rw [borelLeviQuotient_fst]; show Matrix.diagonal ![(p.1 : ℚ), p.2] 0 0 = _; simp))
    (Units.ext (by
      rw [borelLeviQuotient_snd]; show Matrix.diagonal ![(p.1 : ℚ), p.2] 1 1 = _; simp))

/-- The standard parabolics `{GL₂, B}` of `GL₂(ℚ)` (every parabolic of `GL₂` is conjugate to one
of them). -/
def gl2Parabolics : ParabolicSystem GL2 :=
  ⟨{ParabolicDatum.top GL2, borelDatum}, Set.mem_insert _ _⟩

theorem borelDatum_mem : borelDatum ∈ gl2Parabolics.parabolics :=
  Set.mem_insert_of_mem _ (Set.mem_singleton _)

/-- The unipotent matrix `[[1,1],[0,1]]`. -/
def unipotent : GL2 :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- The unipotent matrix as an element of `B`. -/
def unipotentB : borel :=
  ⟨unipotent, show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 by simp⟩

theorem unipotentB_val :
    ((unipotentB : GL2) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1] := rfl

/-- The unipotent matrix as an element of the parabolic of `borelDatum`. -/
def unipotentP : borelDatum.parabolic := unipotentB

theorem levi_unipotent : borelDatum.leviQuotient unipotentP = 1 := by
  show borelLeviQuotient unipotentB = 1
  exact Prod.ext (Units.ext (by simp [borelLeviQuotient_fst, unipotentB_val]))
    (Units.ext (by simp [borelLeviQuotient_snd, unipotentB_val]))

/-- The unipotent local system `n ↦ [[1,1],[0,1]]ⁿ` on `pt/ℤ`. -/
def unipotentLS : LoopGroupoid.{0} ⥤ ActionCategory GL2 PUnit.{1} :=
  ActionCategory.map (zpowersHom GL2 unipotent) (fun _ => PUnit.unit) (fun _ _ => rfl)

/-- The reduction to the Borel `B` of the unipotent `GL₂(ℚ)`-local system `[[1,1],[0,1]]` on
`pt/ℤ` (monodromy upper-triangular). -/
def unipotentReduction : LocalSystemReduction borelDatum unipotentLS where
  toLocalSystem :=
    ActionCategory.map (zpowersHom borel unipotentB) (fun _ => PUnit.unit) (fun _ _ => rfl)
  iso := isoOfVal fun _ => rfl

theorem hv_unipotentReduction {x y : LoopGroupoid.{0}} (γ : x ⟶ y) :
    hv (unipotentReduction.toLocalSystem.map γ) =
      unipotentP ^ (lv γ).toAdd := rfl

theorem hv_unipotentReduction_gen :
    hv (unipotentReduction.toLocalSystem.map gen) = unipotentP := by
  rw [hv_unipotentReduction, lv_gen, toAdd_ofAdd, zpow_one]

/-- The scalar matrix `2`. -/
def scalar2 : GL2 := diagGL (Units.mk0 2 two_ne_zero) (Units.mk0 2 two_ne_zero)

theorem scalar2_det : ((scalar2 : GL2) : Matrix (Fin 2) (Fin 2) ℚ).det = 4 := by
  rw [scalar2, diagGL_val, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num

/-- The scalar local system `n ↦ 2ⁿ` on `pt/ℤ`. -/
def scalarLS : LoopGroupoid.{0} ⥤ ActionCategory GL2 PUnit.{1} :=
  ActionCategory.map (zpowersHom GL2 scalar2) (fun _ => PUnit.unit) (fun _ _ => rfl)

theorem hv_scalarLS_gen : hv (scalarLS.map gen) = scalar2 := by
  show scalar2 ^ (Multiplicative.ofAdd (1 : ℤ)).toAdd = scalar2
  rw [toAdd_ofAdd, zpow_one]

theorem top_levi_ne_one (r : LocalSystemReduction (ParabolicDatum.top GL2) scalarLS) :
    (ParabolicDatum.top GL2).leviQuotient (hv (r.toLocalSystem.map gen)) ≠ 1 := by
  intro h1
  have hx : ((hv (r.toLocalSystem.map gen) : (ParabolicDatum.top GL2).parabolic) : GL2) = 1 := h1
  have key := val_conj r.iso gen
  rw [hv_push, hv_scalarLS_gen] at key
  change _ * ((hv (r.toLocalSystem.map gen) : (ParabolicDatum.top GL2).parabolic) : GL2) = _ at key
  rw [hx, mul_one, eq_comm, mul_eq_right] at key
  have h00 := congrArg (fun g : GL2 => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0) key
  norm_num [scalar2, diagGL_val] at h00

theorem borel_levi_ne_one (r : LocalSystemReduction borelDatum scalarLS) :
    borelDatum.leviQuotient (hv (r.toLocalSystem.map gen)) ≠ 1 := by
  intro h1
  have key := val_conj r.iso gen
  rw [hv_push, hv_scalarLS_gen] at key
  change _ * ((hv (r.toLocalSystem.map gen) : borelDatum.parabolic) : GL2) = _ at key
  generalize hv (r.toLocalSystem.map gen) = x at h1 key
  have hdet := congrArg Matrix.GeneralLinearGroup.det key
  rw [map_mul, map_mul, mul_comm (Matrix.GeneralLinearGroup.det scalar2),
    mul_left_cancel_iff] at hdet
  have e0 : ((x : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1 := by
    have := congrArg (fun p : ℚˣ × ℚˣ => (p.1 : ℚ)) h1
    change ((x : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = ((1 : ℚˣ × ℚˣ).1 : ℚ) at this
    simpa using this
  have e1 : ((x : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 1 := by
    have := congrArg (fun p : ℚˣ × ℚˣ => (p.2 : ℚ)) h1
    change ((x : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = ((1 : ℚˣ × ℚˣ).2 : ℚ) at this
    simpa using this
  have e10 : ((x : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := x.2
  have hxdet : ((x : GL2) : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
    rw [Matrix.det_fin_two, e0, e1, e10]; norm_num
  have hv' := congrArg Units.val hdet
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply, hxdet,
    scalar2_det] at hv'
  norm_num at hv'

/-- Non-instance: the unipotent `GL₂`-local system `[[1,1],[0,1]]` is not semi-simple (its
reduction to `B` does not reduce to the torus). -/
theorem not_isSemisimple_unipotent : ¬ IsSemisimpleLocalSystem gl2Parabolics unipotentLS := by
  intro h
  obtain ⟨β⟩ := h borelDatum borelDatum_mem unipotentReduction
  have key := val_conj β gen
  rw [hv_push, hv_levi, hv_unipotentReduction_gen, levi_unipotent, map_one, one_mul,
    mul_eq_left] at key
  have h01 :=
    congrArg (fun g : borelDatum.parabolic => ((g : GL2) : Matrix (Fin 2) (Fin 2) ℚ) 0 1) key
  change (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 at h01
  simp at h01

/-- Non-instance: the unipotent `GL₂`-local system is not a semi-simplification of itself. -/
theorem not_isSemisimplification_unipotent_self :
    ¬ IsSemisimplification gl2Parabolics unipotentLS unipotentLS :=
  fun h => not_isSemisimple_unipotent h.1

/-- Characterisation: the trivial `GL₂`-local system is a semi-simplification of the unipotent
one `[[1,1],[0,1]]` (through `B`, whose Levi quotient kills the unipotent radical). -/
theorem isSemisimplification_unipotent_trivial :
    IsSemisimplification gl2Parabolics unipotentLS (trivialLS GL2) :=
  ⟨isSemisimple_trivial _, borelDatum, borelDatum_mem, unipotentReduction,
    trivialReduction borelDatum, ⟨isoOfVal fun γ => by
      rw [hv_levi, hv_levi, hv_unipotentReduction, map_zpow, levi_unipotent, one_zpow,
        hv_trivialReduction, map_one]⟩⟩

/-- Non-instance: the trivial `GL₂`-local system is not a semi-simplification of the scalar one
`n ↦ 2ⁿ` (for every parabolic the Levi quotients differ: `det = 4` versus `det = 1`). -/
theorem not_isSemisimplification_scalar_trivial :
    ¬ IsSemisimplification gl2Parabolics scalarLS (trivialLS GL2) := by
  rintro ⟨-, D, hD, r₁, r₂, ⟨β⟩⟩
  have h1 := val_gen_eq_one β (by rw [hv_levi, red_val_one r₂ gen, map_one])
  rw [hv_levi] at h1
  have hD' : D = ParabolicDatum.top GL2 ∨ D = borelDatum := hD
  rcases hD' with rfl | rfl
  · exact top_levi_ne_one r₁ h1
  · exact borel_levi_ne_one r₁ h1

/-- The unipotent `GL₂`-local system lies in `Maps(Rep(GL₂), H)_{(B, triv)}`: it reduces to `B`
with trivial Levi quotient. -/
theorem unipotent_mem_parabolicInductionLocus :
    parabolicInductionLocus {⟨borelDatum, trivialLS borelDatum.Levi⟩} unipotentLS :=
  ⟨_, Set.mem_singleton _, unipotentReduction, ⟨isoOfVal fun γ => by
    rw [hv_levi, hv_unipotentReduction, map_zpow, levi_unipotent, one_zpow, hv_trivialLS]⟩⟩

/-- The scalar `GL₂`-local system `n ↦ 2ⁿ` does not lie in `Maps(Rep(GL₂), H)_{(B, triv)}`,
although it reduces to `B`: its Levi quotient is not trivial. -/
theorem scalar_not_mem_parabolicInductionLocus :
    ¬ parabolicInductionLocus {⟨borelDatum, trivialLS borelDatum.Levi⟩} scalarLS := by
  rintro ⟨c, hc, r, ⟨β⟩⟩
  rw [Set.mem_singleton_iff] at hc
  subst hc
  exact borel_levi_ne_one r (val_gen_eq_one β (hv_trivialLS _ gen))

end GL2

end AlgebraicGeometry.SemisimplificationSanity
