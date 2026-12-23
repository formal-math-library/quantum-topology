import Canon.RepresentationTheory.GeometricLanglands.Relative.SphericalRoot
import Canon.RepresentationTheory.GeometricLanglands.TameLocalSystem
import Mathlib.Algebra.Group.Action.Sum

noncomputable section

open scoped MatrixGroups
open Matrix SphericalVariety

namespace SphericalVariety.Sanity

variable {F : Type*} [Field F]

/-- The one-parameter unipotent subgroup `a ↦ [1, a; 0, 1]` of `PGL₂`. -/
def uu (F : Type*) [Field F] (a : F) : PGL(2, F) :=
  ProjGenLinGroup.mk (GeneralLinearGroup.upperRightHom a)

lemma uu_add (a b : F) : uu F (a + b) = uu F a * uu F b := by
  simp only [uu, AddChar.map_add_eq_mul, map_mul]

lemma uu_mem (a : F) : uu F a ∈ pglUnipotent F :=
  ⟨GeneralLinearGroup.upperRightHom a, ⟨Multiplicative.ofAdd a, rfl⟩, rfl⟩

lemma eq_zero_of_uu_eq_one {a : F} (h : uu F a = 1) : a = 0 := by
  obtain ⟨c, hc⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (h.trans (map_one ProjGenLinGroup.mk).symm)
  have := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F) 0 1) hc
  simpa [Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.coe_scalar] using this

/-- The trivial `𝔾_a`-torsor `Y × F → Y`. -/
@[ext] structure TrivialTorsor (F Y : Type*) where
  /-- The base point. -/
  pt : Y
  /-- The coordinate on the fibre. -/
  coord : F

instance {Y : Type*} [MulAction PGL(2, F) Y] : MulAction PGL(2, F) (TrivialTorsor F Y) where
  smul g p := ⟨g • p.pt, p.coord⟩
  one_smul p := TrivialTorsor.ext (one_smul _ p.pt) rfl
  mul_smul g h p := TrivialTorsor.ext (mul_smul g h p.pt) rfl

instance {Y : Type*} : AddAction F (TrivialTorsor F Y) where
  vadd a p := ⟨p.pt, a + p.coord⟩
  zero_vadd p := TrivialTorsor.ext rfl (zero_add p.coord)
  add_vadd a b p := TrivialTorsor.ext rfl (add_assoc a b p.coord)

/-- The Whittaker torsor `PGL₂ → U\PGL₂`, `F` acting by `a +ᵥ x = x·[1, a; 0, 1]`. -/
@[ext] structure Whittaker (F : Type*) [Field F] where
  /-- The underlying element of `PGL₂`. -/
  val : PGL(2, F)

instance : MulAction PGL(2, F) (Whittaker F) where
  smul g x := ⟨g * x.val⟩
  one_smul x := Whittaker.ext (one_mul x.val)
  mul_smul g h x := Whittaker.ext (mul_assoc g h x.val)

instance : AddAction F (Whittaker F) where
  vadd a x := ⟨x.val * uu F a⟩
  zero_vadd x := Whittaker.ext (by
    change x.val * uu F 0 = x.val
    rw [uu, AddChar.map_zero_eq_one, map_one, mul_one])
  add_vadd a b x := Whittaker.ext (by
    change x.val * uu F (a + b) = x.val * uu F b * uu F a
    rw [add_comm, uu_add, mul_assoc])

/-- The projection of the Whittaker torsor. -/
def Whittaker.proj (x : Whittaker F) : PGL(2, F) ⧸ pglUnipotent F := (x.val : _)

/-- The Borel subgroup `N(U)`. -/
abbrev borel (F : Type*) [Field F] : Subgroup PGL(2, F) :=
  Subgroup.normalizer (pglUnipotent F : Set PGL(2, F))

/-- `[0, 1; 1, 0]`. -/
def wGL (F : Type*) [Field F] : GL (Fin 2) F :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- `[1, 0; 1, 1]`, sending `(0, ∞)` to `(0, 1)`: a point of the open `B`-orbit. -/
def lowerGL (F : Type*) [Field F] : GL (Fin 2) F :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- The base point `x₀ = [1, 0; 1, 1]𝔾_m` of `𝔾_m\PGL₂`. -/
def basePt (F : Type*) [Field F] : PGL(2, F) ⧸ pglTorus F := (ProjGenLinGroup.mk (lowerGL F) : _)

/-- The color `{g·∞ = ∞}` of `𝔾_m\PGL₂`. -/
def colorInf (F : Type*) [Field F] : Set (PGL(2, F) ⧸ pglTorus F) :=
  {y | ∃ g : GL (Fin 2) F, ((ProjGenLinGroup.mk g : PGL(2, F)) : _) = y ∧
    (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0}

/-- The color `{g·0 = ∞}` of `𝔾_m\PGL₂`. -/
def colorZero (F : Type*) [Field F] : Set (PGL(2, F) ⧸ pglTorus F) :=
  {y | ∃ g : GL (Fin 2) F, ((ProjGenLinGroup.mk g : PGL(2, F)) : _) = y ∧
    (g : Matrix (Fin 2) (Fin 2) F) 1 1 = 0}

/-- `a ↦ diag(a, 1)`. -/
def diagHom (F : Type*) [Field F] : Fˣ →* GL (Fin 2) F where
  toFun a := ⟨!![(a : F), 0; 0, 1], !![((a⁻¹ : Fˣ) : F), 0; 0, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma diagHom_conj_upperRight (a : Fˣ) (x : F) :
    diagHom F a * GeneralLinearGroup.upperRightHom x * (diagHom F a)⁻¹ =
      GeneralLinearGroup.upperRightHom ((a : F) * x) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagHom, GeneralLinearGroup.upperRightHom, Matrix.mul_apply, Fin.sum_univ_two]

lemma diag_mem_borel (a : Fˣ) : ProjGenLinGroup.mk (diagHom F a) ∈ borel F := by
  have key : ∀ (b : Fˣ) (x : F), ProjGenLinGroup.mk (diagHom F b) * uu F x *
      (ProjGenLinGroup.mk (diagHom F b))⁻¹ = uu F ((b : F) * x) := fun b x => by
    rw [uu, uu, ← map_inv, ← map_mul, ← map_mul, diagHom_conj_upperRight]
  intro h
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact key a (Multiplicative.toAdd m) ▸ uu_mem _
  · intro hh
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hh
    have : h = uu F (((a⁻¹ : Fˣ) : F) * Multiplicative.toAdd m) := by
      rw [← key, map_inv, map_inv, inv_inv, uu]
      change _ = _ * ProjGenLinGroup.mk (GeneralLinearGroup.upperRightHom.toMonoidHom m) * _
      rw [hm]; group
    exact this ▸ uu_mem _

lemma diag_mem_pglTorus (a : Fˣ) : ProjGenLinGroup.mk (diagHom F a) ∈ pglTorus F :=
  ⟨_, ⟨⟨![(a : F), 1], ![((a⁻¹ : Fˣ) : F), 1], by ext i; fin_cases i <;> simp,
    by ext i; fin_cases i <;> simp⟩, rfl⟩, congrArg ProjGenLinGroup.mk (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagHom])⟩

lemma entry01_eq_zero_of_mk_mem_pglTorus {g : GL (Fin 2) F}
    (h : ProjGenLinGroup.mk g ∈ pglTorus F) : (g : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
  obtain ⟨d, ⟨u, rfl⟩, hd⟩ := h
  obtain ⟨c, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hd
  simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.coe_scalar]

/-- A conjugate of `diag(c, 1)` lies in `U` only for `c = 1` (trace and determinant). -/
lemma eq_one_of_conj_diag_mem (g : PGL(2, F)) (c : Fˣ)
    (h : g * ProjGenLinGroup.mk (diagHom F c) * g⁻¹ ∈ pglUnipotent F) : c = 1 := by
  induction g using ProjGenLinGroup.induction_on with | mk g =>
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := h
  rw [← map_inv, ← map_mul, ← map_mul, ProjGenLinGroup.mk_eq_mk_iff] at hm
  obtain ⟨s, hs⟩ := hm
  have hdet := congrArg (fun k : GL (Fin 2) F => (k : Matrix (Fin 2) (Fin 2) F).det) hs
  have htr := congrArg (fun k : GL (Fin 2) F => (k : Matrix (Fin 2) (Fin 2) F).trace) hs
  simp only [Units.val_mul, Matrix.coe_units_inv] at hdet htr
  rw [Matrix.det_conj g.isUnit] at hdet
  rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _
    ((g : Matrix (Fin 2) (Fin 2) F).isUnit_iff_isUnit_det.mp g.isUnit), one_mul] at htr
  simp [diagHom, GeneralLinearGroup.upperRightHom, GeneralLinearGroup.coe_scalar,
    Matrix.det_fin_two, Matrix.trace_fin_two] at hdet htr
  have hsq : ((c : F) - 1) ^ 2 = 0 := by
    linear_combination (-2 * (s : F) - c - 1) * htr + 4 * hdet
  exact Units.ext (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq))

/-- `N(𝔾_m) ≠ PGL₂` as soon as `F` has a unit `a ≠ 1`: `[1, 1; 0, 1]` does not normalise `𝔾_m`. -/
lemma normalizer_pglTorus_ne_top {a : Fˣ} (ha : a ≠ 1) :
    Subgroup.normalizer (pglTorus F : Set PGL(2, F)) ≠ ⊤ := by
  intro h
  have hu : uu F 1 ∈ Subgroup.normalizer (pglTorus F : Set PGL(2, F)) := h ▸ Subgroup.mem_top _
  have hc := (Subgroup.mem_normalizer_iff.mp hu _).mp (diag_mem_pglTorus a)
  rw [uu, ← map_inv, ← map_mul, ← map_mul] at hc
  have h01 := entry01_eq_zero_of_mk_mem_pglTorus hc
  simp [diagHom, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ha (Units.ext (by simp only [Units.val_one]; linear_combination -h01))

/-- The unipotent element `[1, 1; 0, 1]` is not in the torus `𝔾_m ⊂ PGL₂`. -/
theorem uu_one_not_mem_pglTorus : uu F 1 ∉ pglTorus F := by
  rintro ⟨d, ⟨u, rfl⟩, hd⟩
  obtain ⟨c, hc⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hd
  have := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F) 0 1) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.coe_scalar] at this

/-- `𝔾_m\PGL₂` is of type `T` (the defining case). -/
theorem hasSphericalRootType_t_torus :
    HasSphericalRootType F (TrivialTorsor.pt : TrivialTorsor F (PGL(2, F) ⧸ pglTorus F) → _) .t :=
  ⟨inferInstance, _, MulAction.stabilizer_quotient _⟩

/-- `𝔾_m\PGL₂` is not of type `G`: no point is fixed by all of `PGL₂`. -/
theorem not_hasSphericalRootType_g_torus :
    ¬ HasSphericalRootType F
      (TrivialTorsor.pt : TrivialTorsor F (PGL(2, F) ⧸ pglTorus F) → _) .g := by
  rintro ⟨-, y, hy⟩
  induction y using QuotientGroup.induction_on with | H h =>
  have hmem : h * uu F 1 * h⁻¹ ∈ MulAction.stabilizer PGL(2, F) (h : PGL(2, F) ⧸ pglTorus F) :=
    hy ▸ Subgroup.mem_top _
  rw [MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_mk, QuotientGroup.eq] at hmem
  exact uu_one_not_mem_pglTorus (by simpa [mul_assoc] using hmem)

/-- `N(𝔾_m)\PGL₂` is of type `N`. -/
theorem hasSphericalRootType_n_normalizer :
    HasSphericalRootType F (TrivialTorsor.pt : TrivialTorsor F
      (PGL(2, F) ⧸ Subgroup.normalizer (pglTorus F : Set PGL(2, F))) → _) .n :=
  ⟨inferInstance, _, MulAction.stabilizer_quotient _⟩

/-- A point `PGL₂\PGL₂` is of type `G`. -/
theorem hasSphericalRootType_g_point :
    HasSphericalRootType F (TrivialTorsor.pt : TrivialTorsor F
      (PGL(2, F) ⧸ (⊤ : Subgroup PGL(2, F))) → _) .g :=
  ⟨inferInstance, _, MulAction.stabilizer_quotient _⟩

/-- `𝔾_m\PGL₂ ⊔ pt` is not of type `T`: it is not homogeneous, although a point has stabiliser
`𝔾_m`. -/
theorem not_hasSphericalRootType_t_sum :
    ¬ HasSphericalRootType F (TrivialTorsor.pt : TrivialTorsor F
      ((PGL(2, F) ⧸ pglTorus F) ⊕ (PGL(2, F) ⧸ (⊤ : Subgroup PGL(2, F)))) → _) .t := by
  rintro ⟨h, -⟩
  obtain ⟨g, hg⟩ := h.exists_smul_eq (Sum.inl ((1 : PGL(2, F)) : PGL(2, F) ⧸ pglTorus F))
    (Sum.inr ((1 : PGL(2, F)) : PGL(2, F) ⧸ (⊤ : Subgroup PGL(2, F))))
  simp [Sum.smul_inl] at hg

lemma isUnipotentType_quotient : IsUnipotentType F (PGL(2, F) ⧸ pglUnipotent F) :=
  ⟨pglUnipotent F, le_rfl, Subgroup.le_normalizer,
    by rw [Subgroup.relIndex_self]; exact one_ne_zero, inferInstance, _,
    MulAction.stabilizer_quotient _⟩

/-- A point `PGL₂\PGL₂` is not of type `U`: its stabiliser `PGL₂` is not in the Borel `N(U)`
(`[0, 1; 1, 0]` does not normalise `U`). -/
theorem not_isUnipotentType_point :
    ¬ IsUnipotentType F (PGL(2, F) ⧸ (⊤ : Subgroup PGL(2, F))) := by
  rintro ⟨H, -, hHN, -, -, y, hy⟩
  have hw : ProjGenLinGroup.mk (wGL F) ∈ H :=
    hy ▸ QuotientGroup.subsingleton_quotient_top.elim (ProjGenLinGroup.mk (wGL F) • y) y
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Subgroup.mem_normalizer_iff.mp (hHN hw) (uu F 1)).mp (uu_mem 1)
  rw [uu, ← map_inv, ← map_mul, ← map_mul, ProjGenLinGroup.mk_eq_mk_iff] at hm
  obtain ⟨s, hs⟩ := hm
  have := congrArg (fun k : GL (Fin 2) F => (k : Matrix (Fin 2) (Fin 2) F) 1 0) hs
  simp [wGL, Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.coe_scalar] at this

/-- Over an infinite field, `P¹ = B\PGL₂` is not of type `U`: every stabiliser is a conjugate
`gBg⁻¹`, which contains the infinitely many classes `g·diag(a, 1)·g⁻¹` modulo `U`. -/
theorem not_isUnipotentType_borel_of_infinite [Infinite F] :
    ¬ IsUnipotentType F (PGL(2, F) ⧸ borel F) := by
  rintro ⟨H, -, -, hfin, -, y, hy⟩
  induction y using QuotientGroup.induction_on with | H g =>
  have hmem : ∀ a : Fˣ, g * ProjGenLinGroup.mk (diagHom F a) * g⁻¹ ∈ H := fun a => by
    rw [← hy, MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simpa [mul_assoc] using inv_mem (diag_mem_borel a)
  let φ : Fˣ → H ⧸ (pglUnipotent F).subgroupOf H := fun a => ((⟨_, hmem a⟩ : H) : _)
  have hφ : Function.Injective φ := fun a b hab => by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hab
    have := eq_one_of_conj_diag_mem g (a⁻¹ * b) (by simpa [mul_assoc] using hab)
    exact (inv_mul_eq_one.mp this)
  have := Subgroup.index_ne_zero_iff_finite.mp hfin
  have : Finite Fˣ := Finite.of_injective φ hφ
  have hF : (Set.range ((↑) : Fˣ → F) ∪ {0}).Finite :=
    (Set.finite_range _).union (Set.finite_singleton 0)
  refine Set.infinite_univ (hF.subset fun a _ => ?_)
  by_cases h : a = 0
  exacts [Or.inr h, Or.inl ⟨Units.mk0 a h, rfl⟩]

/-- Over `ℂ` (the source's field), `P¹ = N(U)\PGL₂` (the case `α ∈ Δ(X)`) is not of type `U`:
`U` has infinite index in the Borel. -/
theorem not_isUnipotentType_borel :
    ¬ IsUnipotentType ℂ (PGL(2, ℂ) ⧸ Subgroup.normalizer (pglUnipotent ℂ : Set PGL(2, ℂ))) :=
  not_isUnipotentType_borel_of_infinite

/-- The trivial torsor `Y × F → Y` is an equivariant `𝔾_a`-torsor. -/
theorem isEquivariantGaTorsor_trivial {Y : Type*} [MulAction PGL(2, F) Y] :
    IsEquivariantGaTorsor F (TrivialTorsor.pt : TrivialTorsor F Y → Y) where
  surjective y := ⟨⟨y, 0⟩, rfl⟩
  map_smul _ _ := rfl
  map_vadd _ _ := rfl
  smul_vadd _ _ _ := rfl
  eq_zero_of_vadd_eq a x h := by
    have h' : a + x.coord = x.coord := congrArg TrivialTorsor.coord h
    simpa using h'
  exists_vadd_eq x x' h := ⟨x'.coord - x.coord, TrivialTorsor.ext h (sub_add_cancel _ _)⟩

lemma hasEquivariantSection_trivial {Y : Type*} [MulAction PGL(2, F) Y] :
    HasEquivariantSection F (TrivialTorsor.pt : TrivialTorsor F Y → Y) :=
  ⟨fun y => ⟨y, 0⟩, fun _ => rfl, fun _ _ => rfl⟩

/-- `U\PGL₂` with the trivial torsor is of type `U`. -/
theorem hasSphericalRootType_u_unipotent :
    HasSphericalRootType F (TrivialTorsor.pt : TrivialTorsor F
      (PGL(2, F) ⧸ pglUnipotent F) → _) .u :=
  ⟨isUnipotentType_quotient, isEquivariantGaTorsor_trivial, hasEquivariantSection_trivial⟩

/-- `U\PGL₂` with the trivial torsor is not of type `(U,ψ)`. -/
theorem not_hasSphericalRootType_uPsi_unipotent :
    ¬ HasSphericalRootType F (TrivialTorsor.pt : TrivialTorsor F
      (PGL(2, F) ⧸ pglUnipotent F) → _) .uPsi :=
  fun ⟨_, _, h⟩ => h hasEquivariantSection_trivial

/-- The Whittaker torsor `PGL₂ → U\PGL₂` is an equivariant `𝔾_a`-torsor. -/
theorem isEquivariantGaTorsor_whittaker :
    IsEquivariantGaTorsor F (Whittaker.proj : Whittaker F → _) where
  surjective y := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨⟨x⟩, rfl⟩
  map_smul g x := (MulAction.Quotient.smul_mk (pglUnipotent F) g x.val).symm
  map_vadd a x := QuotientGroup.eq.mpr (by
    change (x.val * uu F a)⁻¹ * x.val ∈ pglUnipotent F
    simpa [mul_assoc] using uu_mem a)
  smul_vadd g a x := Whittaker.ext (mul_assoc g x.val (uu F a)).symm
  eq_zero_of_vadd_eq a x h := by
    have h' : x.val * uu F a = x.val := congrArg Whittaker.val h
    exact eq_zero_of_uu_eq_one (mul_eq_left.mp h')
  exists_vadd_eq x x' h := by
    obtain ⟨v, ⟨m, rfl⟩, hv⟩ := QuotientGroup.eq.mp h
    refine ⟨Multiplicative.toAdd m, Whittaker.ext ?_⟩
    change x.val * uu F (Multiplicative.toAdd m) = x'.val
    rw [uu, ← AddChar.toMonoidHom_apply, hv, mul_inv_cancel_left]

/-- The Whittaker torsor has no `PGL₂`-equivariant section. -/
theorem not_hasEquivariantSection_whittaker :
    ¬ HasEquivariantSection F (Whittaker.proj : Whittaker F → _) := by
  rintro ⟨s, -, hs⟩
  have h1 : uu F 1 • ((1 : PGL(2, F)) : PGL(2, F) ⧸ pglUnipotent F) = ((1 : PGL(2, F)) : _) := by
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simpa using uu_mem (1 : F)
  have h2 := hs (uu F 1) ((1 : PGL(2, F)) : _)
  rw [h1] at h2
  have h3 : (s ((1 : PGL(2, F)) : _)).val = uu F 1 * (s ((1 : PGL(2, F)) : _)).val :=
    congrArg Whittaker.val h2
  exact one_ne_zero (eq_zero_of_uu_eq_one (right_eq_mul.mp h3))

/-- `(U,ψ)\PGL₂` (the Whittaker torsor over `U\PGL₂`) is of type `(U,ψ)`. -/
theorem hasSphericalRootType_uPsi_whittaker :
    HasSphericalRootType F (Whittaker.proj : Whittaker F → _) .uPsi :=
  ⟨isUnipotentType_quotient, isEquivariantGaTorsor_whittaker, not_hasEquivariantSection_whittaker⟩

/-- The Whittaker torsor `PGL₂(ℂ) → U\PGL₂(ℂ)`, `𝔾_a` acting through `U`, over the source's
standing field (algebraically closed, characteristic `0`): the reduced torsor `Ψ_α` of a root of
type `(U,ψ)`, an equivariant `𝔾_a`-torsor with no equivariant section. -/
theorem isEquivariantGaTorsor_whittaker_complex :
    IsEquivariantGaTorsor ℂ (Whittaker.proj : Whittaker ℂ → _) :=
  isEquivariantGaTorsor_whittaker

/-- A family of rank-one quotients containing `N(𝔾_m)\PGL₂` (and `𝔾_m\PGL₂`) has a root of
type `N`. -/
theorem hasSphericalRootOfTypeN_pair :
    HasSphericalRootOfTypeN F (fun b : Bool => PGL(2, F) ⧸
      cond b (Subgroup.normalizer (pglTorus F : Set PGL(2, F))) (pglTorus F)) :=
  ⟨true, inferInstance, _, MulAction.stabilizer_quotient _⟩

/-- With no simple roots outside `Δ(X)` there is no root of type `N`. -/
theorem not_hasSphericalRootOfTypeN_empty :
    ¬ HasSphericalRootOfTypeN F (fun _ : Empty => PGL(2, F) ⧸ pglTorus F) :=
  fun ⟨e, _⟩ => e.elim

/-- The one-point family (a single rank-one quotient `PGL₂\PGL₂`, of type `G`) has no root of
type `N` over `ℂ`: `N(𝔾_m) ≠ PGL₂`. -/
theorem not_hasSphericalRootOfTypeN_point :
    ¬ HasSphericalRootOfTypeN ℂ (fun _ : Unit => PGL(2, ℂ) ⧸ (⊤ : Subgroup PGL(2, ℂ))) := by
  rintro ⟨_, -, y, hy⟩
  refine normalizer_pglTorus_ne_top (a := Units.mk0 (2 : ℂ) two_ne_zero)
    (fun h => by norm_num [Units.ext_iff] at h) ?_
  rw [← hy]
  exact eq_top_iff.mpr fun g _ => QuotientGroup.subsingleton_quotient_top.elim (g • y) y

/-- The color `{g·∞ = ∞}` of `𝔾_m\PGL₂` is of even sphere type (`P = G`). -/
theorem isEvenSphereColor_colorInf :
    IsEvenSphereColor (borel F) (basePt F) (· = ⊤) (colorInf F) :=
  ⟨⊤, le_top, rfl, (ProjGenLinGroup.mk (lowerGL F))⁻¹, Subgroup.mem_top _, 1,
    by simp [basePt, MulAction.Quotient.smul_mk], by simp⟩

/-- The color `{g·0 = ∞}` of `𝔾_m\PGL₂` is of even sphere type (`P = G`). -/
theorem isEvenSphereColor_colorZero :
    IsEvenSphereColor (borel F) (basePt F) (· = ⊤) (colorZero F) :=
  ⟨⊤, le_top, rfl, ProjGenLinGroup.mk (wGL F) * (ProjGenLinGroup.mk (lowerGL F))⁻¹,
    Subgroup.mem_top _, wGL F, by simp [basePt, MulAction.Quotient.smul_mk, mul_assoc],
    by simp [wGL]⟩

open Classical in
/-- For `𝔾_m\PGL₂`, `C_X` has two elements: both colors are of even sphere type (eq. (4.10)). -/
theorem card_evenSphereColors_torus {N : Type*} [AddCommGroup N] (v : Fin 2 → N) :
    Multiset.card (evenSphereColors v fun i =>
      IsEvenSphereColor (borel F) (basePt F) (· = ⊤) (![colorInf F, colorZero F] i)) = 2 := by
  rw [evenSphereColors, Finset.filter_true_of_mem fun i _ => by
    fin_cases i
    exacts [isEvenSphereColor_colorInf, isEvenSphereColor_colorZero]]
  simp

/-- A parabolic not containing `B` (here `𝔾_m`) contributes no colors of even sphere type. -/
theorem not_isEvenSphereColor_nonstandard :
    ¬ IsEvenSphereColor (borel F) (basePt F) (· = pglTorus F) Set.univ := by
  rintro ⟨P, hBP, rfl, -⟩
  exact uu_one_not_mem_pglTorus (hBP (Subgroup.le_normalizer (uu_mem 1)))

/-- When `G` is the only parabolic of even sphere type, the spherical roots of even sphere type are
exactly the root attached to `G`. -/
theorem isEvenSphereRoot_top_iff {N : Type*} (root : Subgroup PGL(2, F) → N) (γ : N) :
    IsEvenSphereRoot PGL(2, F) (borel F) (· = ⊤) root γ ↔ γ = root ⊤ :=
  ⟨fun ⟨_, _, hP, h⟩ => hP ▸ h.symm, fun h => ⟨⊤, le_top, rfl, h.symm⟩⟩

/-- If no parabolic is of even sphere type, no spherical root is of even sphere type. -/
theorem not_isEvenSphereRoot_false {G N : Type*} [Group G] (B : Subgroup G)
    (root : Subgroup G → N) (γ : N) : ¬ IsEvenSphereRoot G B (fun _ => False) root γ :=
  fun ⟨_, _, h, _⟩ => h

/-- A parabolic not containing `B` (here `𝔾_m`) contributes no spherical root of even sphere
type. -/
theorem not_isEvenSphereRoot_nonstandard {N : Type*} (root : Subgroup PGL(2, F) → N) (γ : N) :
    ¬ IsEvenSphereRoot PGL(2, F) (borel F) (· = pglTorus F) root γ := by
  rintro ⟨P, hBP, rfl, -⟩
  exact uu_one_not_mem_pglTorus (hBP (Subgroup.le_normalizer (uu_mem 1)))

end SphericalVariety.Sanity
