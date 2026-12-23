import Canon.RepresentationTheory.Smooth.RationalCharacter
import Canon.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup.Sanity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.MetricSpace.Ultra.Basic

universe u

open CategoryTheory MeasureTheory AlgebraicGeometry AffineGroupScheme TopologicalSpace
open scoped NNReal ENNReal ComplexConjugate

noncomputable section Helpers

variable (p : ℕ) [Fact p.Prime]

/-- The absolute value `x ↦ ‖x‖_p` of `ℚ_[p]ˣ`, with values in `ℂˣ`. -/
def padicAbsChar : ℚ_[p]ˣ →* ℂˣ :=
  Units.map (Complex.ofRealHom.toMonoidHom.comp (normHom : ℚ_[p] →*₀ ℝ).toMonoidHom)

/-- `p` as a unit of `ℚ_[p]`. -/
def padicUnitP : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

/-- `|·|_p` as a quasi-character (continuous homomorphism) `ℚ_[p]ˣ →ₜ* ℂˣ`. -/
def padicAbsQuasiChar : ℚ_[p]ˣ →ₜ* ℂˣ where
  toMonoidHom := padicAbsChar p
  continuous_toFun := Continuous.units_map _ (Complex.continuous_ofReal.comp continuous_norm)

/-- The identity character `t ↦ t` of `𝔾_m` over `ℝ`, an element of `X(𝔾_m)`. -/
def gmIdChar : characterGroup (multiplicativeGroup ℝ) :=
  ⟨fun _ => MonoidHom.id _, fun _ _ _ _ => rfl⟩

/-- The Haar measure of the trivial group `Unit` with `μ(Unit) = 1`. -/
noncomputable def rationalCharUnitHaar : Measure Unit :=
  Measure.haarMeasure (⊤ : PositiveCompacts Unit)

end Helpers

section Plumbing

variable (p : ℕ) [Fact p.Prime]

theorem padicAbsChar_apply (x : ℚ_[p]ˣ) :
    (padicAbsChar p x : ℂ) = ((‖(x : ℚ_[p])‖ : ℝ) : ℂ) :=
  rfl

theorem padicAbsChar_ker :
    ((padicAbsChar p).ker : Set ℚ_[p]ˣ) = Units.val ⁻¹' Metric.sphere 0 1 := by
  ext x
  simp [MonoidHom.mem_ker, Units.ext_iff, padicAbsChar_apply]

theorem norm_padicUnitP : ‖((padicUnitP p : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [padicUnitP, Units.val_mk0, Padic.norm_p]

theorem unitHaar_univ : rationalCharUnitHaar Set.univ = 1 := by
  simpa [rationalCharUnitHaar] using Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts Unit))

instance : rationalCharUnitHaar.IsHaarMeasure := by
  unfold rationalCharUnitHaar; infer_instance

theorem subgroup_unit_coe (H : Subgroup Unit) : (H : Set Unit) = Set.univ :=
  Set.eq_univ_of_forall fun x => by rw [Subsingleton.elim x 1]; exact H.one_mem

end Plumbing

namespace AlgebraicGeometry.AffineGroupScheme

/-- The image of `g ∈ G(K)` in `G(R)`. -/
private noncomputable def pointAt {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    (g : G.obj (.of K K)) (R : CommAlgCat.{u} K) : G.obj R :=
  (G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom g

private theorem hom_inv_apply {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    (e : G ≅ G) (R : CommAlgCat.{u} K) (g : G.obj R) :
    (e.hom.app R).hom ((e.inv.app R).hom g) = g :=
  congrArg (fun f : G ⟶ G => (f.app R).hom g) e.inv_hom_id

/-- An automorphism `e` of `G` is undone on coordinate rings by an endomorphism. -/
private theorem exists_comp_homEquiv_symm {K : Type u} [Field K]
    {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} (e : G ≅ G) {A : CommAlgCat.{u} K}
    (c : (G ⋙ forget GrpCat).CorepresentableBy A) :
    ∃ b : A ⟶ A, ∀ (R : CommAlgCat.{u} K) (v : G.obj R),
      b ≫ (c.homEquiv.symm ((e.hom.app R).hom v) : A ⟶ R) = c.homEquiv.symm v := by
  let b : A ⟶ A := c.homEquiv.symm ((e.inv.app A).hom (c.homEquiv (𝟙 A)))
  refine ⟨b, fun R v => c.homEquiv.injective ?_⟩
  let φ : A ⟶ R := c.homEquiv.symm ((e.hom.app R).hom v)
  have h1 : c.homEquiv φ = (e.hom.app R).hom v := Equiv.apply_symm_apply c.homEquiv _
  have h2 : c.homEquiv (b ≫ φ) = (G.map φ).hom (c.homEquiv b) := c.homEquiv_comp φ b
  have h3 : c.homEquiv b = (e.inv.app A).hom (c.homEquiv (𝟙 A)) :=
    Equiv.apply_symm_apply c.homEquiv _
  have h4 : ∀ x : G.obj A, (G.map φ).hom ((e.inv.app A).hom x) =
      (e.inv.app R).hom ((G.map φ).hom x) := fun x =>
    (congrArg (fun k : G.obj A ⟶ G.obj R => k.hom x) (e.inv.naturality φ)).symm
  have h5 : (G.map φ).hom (c.homEquiv (𝟙 A)) = c.homEquiv φ :=
    (c.homEquiv_comp φ (𝟙 A)).symm.trans (congrArg c.homEquiv (Category.id_comp φ))
  have h6 : c.homEquiv (b ≫ φ) = v :=
    h2.trans ((congrArg (G.map φ).hom h3).trans ((h4 _).trans
      ((congrArg (e.inv.app R).hom (h5.trans h1)).trans (hom_inv_apply e.symm R v))))
  exact h6.trans (Equiv.apply_symm_apply c.homEquiv v).symm

private theorem isClosedEmbedding_comp_iso {K : Type u} [Field K]
    {G H : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
    [(H ⋙ forget GrpCat).IsCorepresentable] {f : H ⟶ G} (hf : IsClosedEmbedding f)
    (e : G ≅ G) : IsClosedEmbedding (f ≫ e.hom) := by
  unfold IsClosedEmbedding at hf ⊢
  obtain ⟨b, hb⟩ := exists_comp_homEquiv_symm e (G ⋙ forget GrpCat).corepresentableBy
  intro y
  obtain ⟨x, hx⟩ := hf y
  exact ⟨b.hom x, (congrArg (fun m : (G ⋙ forget GrpCat).coreprX ⟶
    (H ⋙ forget GrpCat).coreprX => m.hom x) (hb (H ⋙ forget GrpCat).coreprX
      ((f.app (H ⋙ forget GrpCat).coreprX).hom (H ⋙ forget GrpCat).coreprx))).trans hx⟩

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The image of a closed subgroup under an automorphism `e` of `G`. -/
private noncomputable def transport (e : G ≅ G) (P : ClosedSubgroup G) : ClosedSubgroup G :=
  { P with
    ι := P.ι ≫ e.hom
    isClosedEmbedding := isClosedEmbedding_comp_iso P.isClosedEmbedding e }

private theorem mem_range_transport (e : G ≅ G) (P : ClosedSubgroup G) (R : CommAlgCat.{u} K)
    (g : G.obj R) : g ∈ ((transport e P).ι.app R).hom.range ↔
      (e.inv.app R).hom g ∈ (P.ι.app R).hom.range := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (hom_inv_apply e.symm R ((P.ι.app R).hom y)).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change (e.hom.app R).hom ((P.ι.app R).hom y) = g
    rw [hy, hom_inv_apply]

private theorem isBorel_transport (e : G ≅ G) {B : ClosedSubgroup G} (hB : B.IsBorel) :
    (transport e B).IsBorel := by
  let e' := Functor.isoWhiskerLeft
    (CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)) e
  refine ⟨hB.1, hB.2.1, hB.2.2.1, fun Q h1 h2 h3 hle R => ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := hB.2.2.2 (transport e'.symm Q) h1 h2 h3 (fun S => by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := hle S ⟨x, rfl⟩
    exact ⟨w, (congrArg (e'.inv.app S).hom hw).trans (hom_inv_apply e'.symm S
      ((B.ι.app ((CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)).obj S)).hom x))⟩)
    R ⟨y, rfl⟩
  exact ⟨z, (congrArg (e'.hom.app R).hom hz).trans (hom_inv_apply e' R ((Q.ι.app R).hom y))⟩

private theorem isParabolic_transport (e : G ≅ G) {P : ClosedSubgroup G} (hP : P.IsParabolic) :
    (transport e P).IsParabolic := by
  obtain ⟨hs, B, hB, hle⟩ := hP
  refine ⟨hs, transport (Functor.isoWhiskerLeft _ e) B, isBorel_transport _ hB, fun R => ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hle R ⟨x, rfl⟩
  exact ⟨y, congrArg (e.hom.app _).hom hy⟩

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- The image of `g ∈ G(K)` in `G(K)` is `g`. -/
theorem pointAt_self (g : G.obj (.of K K)) : pointAt G g (.of K K) = g := by
  have h : CommAlgCat.ofHom (Algebra.ofId K K) = 𝟙 (CommAlgCat.of K K) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  rw [pointAt, h, G.map_id]
  rfl

/-- The image of a minimal parabolic subgroup under an automorphism `e` of `G` is a minimal
parabolic subgroup. -/
theorem isMinimalParabolic_transport (e : G ≅ G) {P : ClosedSubgroup G}
    (hP : P.IsMinimalParabolic) : (transport e P).IsMinimalParabolic := by
  refine ⟨isParabolic_transport e hP.1, fun Q hQ hle R => ?_⟩
  have h := hP.2 (transport e.symm Q) (isParabolic_transport e.symm hQ) (fun S => by
    rintro _ ⟨y, rfl⟩
    exact (mem_range_transport e P S _).mp (hle S ⟨y, rfl⟩)) R
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := h ⟨y, rfl⟩
  refine ⟨z, ?_⟩
  change (e.inv.app R).hom ((Q.ι.app R).hom z) = (P.ι.app R).hom y at hz
  change (Q.ι.app R).hom z = (e.hom.app R).hom ((P.ι.app R).hom y)
  rw [← hz, hom_inv_apply]

end AlgebraicGeometry.AffineGroupScheme

section Characters

variable (p : ℕ) [Fact p.Prime]

/-- The absolute value `|·|_p` of `ℚ_[p]ˣ` is a character: its kernel, `ℤ_[p]ˣ`, is open.
Catalogue: nt-def-character-of-a-topological-group-2. -/
theorem padicAbsChar_mem_smoothCharacters : padicAbsChar p ∈ smoothCharacters ℚ_[p]ˣ ℂ := by
  show IsOpen ((padicAbsChar p).ker : Set ℚ_[p]ˣ)
  rw [padicAbsChar_ker]
  exact (IsUltrametricDist.isOpen_sphere (0 : ℚ_[p]) one_ne_zero).preimage Units.continuous_val

/-- Non-instance: the identity `ℝˣ → ℝˣ` is a continuous homomorphism but not a character, its
kernel `{1}` not being open.
Catalogue: nt-def-character-of-a-topological-group-2. -/
theorem id_not_mem_smoothCharacters : MonoidHom.id ℝˣ ∉ smoothCharacters ℝˣ ℝ := by
  intro h
  change IsOpen ((MonoidHom.id ℝˣ).ker : Set ℝˣ) at h
  rw [MonoidHom.ker_id, Subgroup.coe_bot] at h
  have h' := (Units.isOpenMap_val : IsOpenMap (Units.val : ℝˣ → ℝ)) _ h
  rw [Set.image_singleton, Units.val_one] at h'
  exact not_isOpen_singleton (1 : ℝ) h'

/-- Agreement (quasi-characters are Mathlib's `G →ₜ* ℂˣ`): the quasi-character `|·|_p` of
`ℚ_[p]ˣ` is not unitary, its value at `p` being `p⁻¹`.
Catalogue: nt-def-quasi-character. -/
theorem padicAbsQuasiChar_apply_p : (padicAbsQuasiChar p (padicUnitP p) : ℂ) = (p : ℂ)⁻¹ := by
  show (padicAbsChar p (padicUnitP p) : ℂ) = _
  rw [padicAbsChar_apply, norm_padicUnitP]; push_cast; rfl

/-- Agreement with the source's example: for `F = ℂ` and `ε` complex conjugation, a character is
unitary iff `|χ(g)| = 1` for all `g`.
Catalogue: nt-def-unitary-character. -/
theorem mem_unitaryCharacters_conj_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →* ℂˣ) :
    χ ∈ unitaryCharacters G ℂ (starRingEnd ℂ) ↔
      χ ∈ smoothCharacters G ℂ ∧ ∀ g, ‖(χ g : ℂ)‖ = 1 := by
  show (χ ∈ smoothCharacters G ℂ ∧ ∀ g, (χ g : ℂ) * conj (χ g : ℂ) = 1) ↔ _
  refine and_congr_right fun _ => forall_congr' fun g => ?_
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_eq_one,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- Non-instance: `|·|_p` is a character of `ℚ_[p]ˣ` but not unitary, `|p|_p = p⁻¹ ≠ 1`.
Catalogue: nt-def-unitary-character. -/
theorem padicAbsChar_not_mem_unitaryCharacters :
    padicAbsChar p ∉ unitaryCharacters ℚ_[p]ˣ ℂ (starRingEnd ℂ) := by
  rw [mem_unitaryCharacters_conj_iff]
  rintro ⟨-, h⟩
  have h1 := h (padicUnitP p)
  rw [padicAbsChar_apply, Complex.norm_real, norm_norm, norm_padicUnitP, inv_eq_one,
    Nat.cast_eq_one] at h1
  exact (Fact.out : p.Prime).ne_one h1

end Characters

/-- On the trivial group, `½ μ` (`μ(Unit) = 1`) is a rational Haar measure, with
`μ(Unit) = ½` on the compact open subgroup `Unit`.
Catalogue: nt-def-rational-haar-measure. -/
theorem half_unitHaar_isRationalHaar : ((2 : ℝ≥0∞)⁻¹ • rationalCharUnitHaar).IsRationalHaar :=
  ⟨Measure.IsHaarMeasure.smul rationalCharUnitHaar (by simp) (by simp), ⊤, isOpen_univ,
    isCompact_univ, 2⁻¹, by
    rw [Measure.smul_apply, Subgroup.coe_top, unitHaar_univ, smul_eq_mul, mul_one,
      NNRat.cast_inv, show ((2 : ℚ≥0) : ℝ≥0) = 2 by norm_cast, ENNReal.coe_inv_two]⟩

/-- Non-instance: `π μ` is a Haar measure on the trivial group but not rational: its only compact
open subgroup has measure `π ∉ ℚ`.
Catalogue: nt-def-rational-haar-measure. -/
theorem pi_unitHaar_not_isRationalHaar :
    ¬ (ENNReal.ofReal Real.pi • rationalCharUnitHaar).IsRationalHaar := by
  rintro ⟨-, H, -, -, q, hq⟩
  rw [Measure.smul_apply, subgroup_unit_coe, unitHaar_univ, smul_eq_mul, mul_one] at hq
  have h := congrArg ENNReal.toReal hq
  rw [ENNReal.toReal_ofReal Real.pi_pos.le, ENNReal.coe_toReal] at h
  exact irrational_pi.ne_rat (q : ℚ) (by rw [h]; norm_cast)

section CountMultiplicativeInt

/-- The discrete σ-algebra on `Multiplicative ℤ` (whose topology, that of `ℤ`, is discrete). -/
local instance multiplicativeIntMeasurableSpace : MeasurableSpace (Multiplicative ℤ) := ⊤

local instance : DiscreteMeasurableSpace (Multiplicative ℤ) := ⟨fun _ => trivial⟩

theorem count_multiplicativeInt_isHaarMeasure :
    (Measure.count : Measure (Multiplicative ℤ)).IsHaarMeasure where
  lt_top_of_isCompact _ hK := Measure.count_apply_lt_top.2 hK.finite_of_discrete
  open_pos _ _ hU := Measure.count_ne_zero_iff.2 hU

/-- On the discrete group `Multiplicative ℤ` the counting measure is a rational Haar
measure (the compact open subgroup `⊥` has measure `1`), while the whole group has measure `∞`:
rationality is read on a compact open subgroup, not on `G`.
Catalogue: nt-def-rational-haar-measure. -/
theorem count_multiplicativeInt_isRationalHaar :
    (Measure.count : Measure (Multiplicative ℤ)).IsRationalHaar ∧
      Measure.count (Set.univ : Set (Multiplicative ℤ)) = ∞ :=
  ⟨⟨count_multiplicativeInt_isHaarMeasure, ⊥, isOpen_discrete _, by
      rw [Subgroup.coe_bot]; exact isCompact_singleton, 1, by
      rw [Subgroup.coe_bot, Measure.count_singleton]; simp⟩,
    Measure.count_apply_infinite Set.infinite_univ⟩

end CountMultiplicativeInt

/-- `β·γ` for `γ = id ∈ X(𝔾_m)` and `β : ℝˣ → ℂˣ` the inclusion takes `2` to `2`.
Catalogue: nt-con-composite-complex-character-and-the-norm-of-a-rational-chara. -/
theorem compRationalCharacter_gmIdChar_two :
    (compRationalCharacter (Units.map Complex.ofRealHom.toMonoidHom) gmIdChar
      (Units.mk0 (2 : ℝ) two_ne_zero) : ℂ) = 2 := by
  show ((2 : ℝ) : ℂ) = 2
  push_cast; rfl

/-- Degenerate case: `β·1 = 1` for the trivial rational character.
Catalogue: nt-con-composite-complex-character-and-the-norm-of-a-rational-chara. -/
theorem compRationalCharacter_one {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (β : Kˣ →* ℂˣ) :
    compRationalCharacter β (1 : characterGroup G) = 1 :=
  MonoidHom.ext fun _ => map_one β

/-- The norm `|id|` of the identity character of `𝔾_m` over `ℝ` (`v = |·|`) takes `-2` to
`2`.
Catalogue: nt-con-composite-complex-character-and-the-norm-of-a-rational-chara. -/
theorem rationalCharacterNorm_gmIdChar_neg_two :
    (rationalCharacterNorm AbsoluteValue.abs gmIdChar
      (Units.mk0 (-2 : ℝ) (by norm_num)) : ℂ) = 2 := by
  show (((|(-2 : ℝ)|) : ℝ) : ℂ) = 2
  norm_num

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- Degenerate case: `m(α) = 0` exactly when the root space `g_α` is trivial.
Catalogue: nt-def-rational-modulus-character-of-p. -/
theorem hasRootMultiplicity_zero_iff (S : ClosedSubgroup G) (α : characterGroup S.group) :
    S.HasRootMultiplicity α 0 ↔ S.rootSpace α = {1} := by
  constructor
  · rintro ⟨b, -, hb⟩
    rw [← hb, Set.range_unique]
    simp
  · intro h
    exact ⟨Fin.elim0, fun x y _ => Subsingleton.elim x y, by rw [h, Set.range_unique]; simp⟩

end AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.RationalCharacterExample

open ParabolicSubgroupExample ParabolicSubgroupExample.GL2Model

/-- The diagonal `b ↦ (b₁₁, b₂₂)` of `B(R)`, with values in `Rˣ × Rˣ`. -/
def diagUnits (R : Type) [CommRing R] : bSub R →* Rˣ × Rˣ :=
  MulEquiv.prodUnits.toMonoidHom.comp ((Units.map (diagHom R)).comp toUnits.toMonoidHom)

theorem val_diagUnits_fst (R : Type) [CommRing R] (b : bSub R) :
    (((diagUnits R b).1 : Rˣ) : R) = (b.1 : Matrix (Fin 2) (Fin 2) R) 0 0 :=
  rfl

theorem val_diagUnits_snd (R : Type) [CommRing R] (b : bSub R) :
    (((diagUnits R b).2 : Rˣ) : R) = (b.1 : Matrix (Fin 2) (Fin 2) R) 1 1 :=
  rfl

/-- `b ↦ b₁₁ / b₂₂` on `B(R)`. -/
def borelAlphaHom (R : Type) [CommRing R] : bSub R →* Rˣ :=
  (MonoidHom.fst Rˣ Rˣ * (MonoidHom.snd Rˣ Rˣ)⁻¹).comp (diagUnits R)

/-- The rational character `b ↦ b₁₁ / b₂₂` of the Borel `B` of `GL₂` over `𝔽₂`: the simple root
`α` extended from `T` to `B` through `B → B/N = T`. -/
def borelAlpha : characterGroup borel.group :=
  ⟨fun R => borelAlphaHom R, fun R S φ g => by
    have h : diagUnits S ((borel.group.map φ).hom g) =
        (Units.map (φ.hom : R →* S) (diagUnits R g).1,
          Units.map (φ.hom : R →* S) (diagUnits R g).2) :=
      Prod.ext (Units.ext rfl) (Units.ext rfl)
    refine (congrArg (fun x : (S : Type)ˣ × (S : Type)ˣ => x.1 * x.2⁻¹) h).trans ?_
    change _ = Units.map _ ((diagUnits R g).1 * ((diagUnits R g).2)⁻¹)
    rw [map_mul, map_inv]⟩

/-- The simple root `α : diag(a, d) ↦ a / d` of the diagonal torus `T` of `GL₂` over `𝔽₂`. -/
private def alphaChar : characterGroup torus.group :=
  ⟨fun R => (Pi.evalMonoidHom (fun _ : Fin 2 => (R : Type)ˣ) 0 *
      (Pi.evalMonoidHom (fun _ : Fin 2 => (R : Type)ˣ) 1)⁻¹ :
        (Fin 2 → (R : Type)ˣ) →* (R : Type)ˣ), fun R S φ g => by
    have key : ∀ a : Fin 2 → (R : Type)ˣ,
        Units.map (φ.hom : R →* S) (a 0) * (Units.map (φ.hom : R →* S) (a 1))⁻¹ =
          Units.map (φ.hom : R →* S) (a 0 * (a 1)⁻¹) := fun a => by rw [map_mul, map_inv]
    exact key g⟩

/-- On `B ∩ T`, `borelAlpha` is `α`. -/
theorem borelAlpha_apply (R : CommAlgCat.{0} (ZMod 2)) (a : torus.group.obj R)
    (p : borel.group.obj R) (h : (borel.ι.app R).hom p = (torus.ι.app R).hom a) :
    borelAlpha.1 R p = alphaChar.1 R a := by
  have hp : p.1 = diagT R a := (glMatEquiv_ιB (ZMod 2) R p).symm.trans
    ((congrArg _ h).trans (glMatEquiv_ιT (ZMod 2) R a))
  have h0 : (diagUnits R p).1 = a 0 := Units.ext ((congrArg (fun M : (Matrix (Fin 2) (Fin 2)
    (R : Type))ˣ => (M : Matrix (Fin 2) (Fin 2) (R : Type)) 0 0) hp).trans rfl)
  have h1 : (diagUnits R p).2 = a 1 := Units.ext ((congrArg (fun M : (Matrix (Fin 2) (Fin 2)
    (R : Type))ˣ => (M : Matrix (Fin 2) (Fin 2) (R : Type)) 1 1) hp).trans rfl)
  change (diagUnits R p).1 * ((diagUnits R p).2)⁻¹ = a 0 * (a 1)⁻¹
  rw [h0, h1]

/-- The unit `1 + ε` of `𝔽₂[ε]`. -/
private def epsUnit : (DualNumber (ZMod 2))ˣ where
  val := 1 + DualNumber.eps
  inv := 1 - DualNumber.eps
  val_inv := by
    have h : (DualNumber.eps * DualNumber.eps : DualNumber (ZMod 2)) = 0 := DualNumber.eps_mul_eps
    linear_combination (-1 : DualNumber (ZMod 2)) * h
  inv_val := by
    have h : (DualNumber.eps * DualNumber.eps : DualNumber (ZMod 2)) = 0 := DualNumber.eps_mul_eps
    linear_combination (-1 : DualNumber (ZMod 2)) * h

/-- `γ_∅` is not trivial: on `T ⊆ B` it is `α ≠ 1`. -/
theorem borelAlpha_ne_one : borelAlpha ≠ 1 := by
  intro h
  let R : CommAlgCat.{0} (ZMod 2) := .of (ZMod 2) (DualNumber (ZMod 2))
  let a : torus.group.obj R := (![epsUnit, 1] : Fin 2 → (DualNumber (ZMod 2))ˣ)
  let p : borel.group.obj R := (⟨diagT R a, rfl⟩ : bSub R)
  have h1 : epsUnit * (1 : (DualNumber (ZMod 2))ˣ)⁻¹ = 1 :=
    (borelAlpha_apply R a p rfl).symm.trans
      (congrArg (fun χ : characterGroup borel.group => χ.1 R p) h)
  rw [inv_one, mul_one] at h1
  have h2 := congrArg (fun v : (DualNumber (ZMod 2))ˣ => (v : DualNumber (ZMod 2)).snd) h1
  simp [epsUnit] at h2

/-- The matrix of a point of `GL₂` is natural. -/
private theorem glMat_map {R S : CommAlgCat.{0} (ZMod 2)} (φ : R ⟶ S)
    (g : (GL2 (ZMod 2)).obj R) :
    glMatEquiv (ZMod 2) 2 S (((GL2 (ZMod 2)).map φ).hom g) =
      Units.map (φ.hom.toRingHom.mapMatrix : Matrix (Fin 2) (Fin 2) R →+* _).toMonoidHom
        (glMatEquiv (ZMod 2) 2 R g) :=
  glMatEquiv_map (ZMod 2) 2 φ.hom g

/-- The matrix of a product. -/
private theorem glMat_mul {S : CommAlgCat.{0} (ZMod 2)} (x y : (GL2 (ZMod 2)).obj S) :
    glMatEquiv (ZMod 2) 2 S (x * y) =
      glMatEquiv (ZMod 2) 2 S x * glMatEquiv (ZMod 2) 2 S y :=
  map_mul _ x y

/-- The matrix of an element of `Lie(GL₂)`. -/
private def lieMat (x : lieAlgebra (GL2 (ZMod 2))) :
    (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2)))ˣ :=
  glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (DualNumber (ZMod 2))) x.1

/-- The entry `N_ij` of `1 + εN ∈ Lie(GL₂)`. -/
private def lieEnt (x : lieAlgebra (GL2 (ZMod 2))) (i j : Fin 2) : ZMod 2 :=
  ((lieMat x : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) i j).snd

/-- `ε ↦ 0`. -/
private def augment :
    CommAlgCat.of (ZMod 2) (DualNumber (ZMod 2)) ⟶ CommAlgCat.of (ZMod 2) (ZMod 2) :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2))

private theorem lieMat_fst (x : lieAlgebra (GL2 (ZMod 2))) (i j : Fin 2) :
    ((lieMat x : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) i j).fst =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j := by
  have h : ((GL2 (ZMod 2)).map augment).hom x.1 = 1 := MonoidHom.mem_ker.mp x.2
  have h' := (glMat_map augment x.1).symm.trans
    ((congrArg (glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2))) h).trans (map_one _))
  exact congrArg (fun u : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ =>
    (u : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j) h'

private theorem lie_ext {x y : lieAlgebra (GL2 (ZMod 2))}
    (h : ∀ i j, lieEnt x i j = lieEnt y i j) : x = y := by
  refine Subtype.ext ((glMatEquiv (ZMod 2) 2
    (CommAlgCat.of (ZMod 2) (DualNumber (ZMod 2)))).injective (Units.ext (Matrix.ext fun i j => ?_)))
  exact TrivSqZeroExt.ext ((lieMat_fst x i j).trans (lieMat_fst y i j).symm) (h i j)

/-- `N_ij(c • x) = c N_ij(x)` in `Lie(GL₂)`. -/
theorem lieEnt_smul (c : ZMod 2) (x : lieAlgebra (GL2 (ZMod 2))) (i j : Fin 2) :
    lieEnt (c • x) i j = c * lieEnt x i j := by
  have h := glMat_map (CommAlgCat.ofHom
    (TrivSqZeroExt.map (c • LinearMap.id (R := ZMod 2) (M := ZMod 2)))) x.1
  have h2 := congrArg (fun u : (Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2)))ˣ =>
    ((u : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) i j).snd) h
  exact h2.trans ((TrivSqZeroExt.snd_map (c • LinearMap.id (R := ZMod 2) (M := ZMod 2))
    ((lieMat x : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) i j)).trans rfl)

/-- `ε ∈ 𝔾_a(𝔽₂[ε])`, the point `1 + εE₁₂` of `N`. -/
def uEps : (uFun (ZMod 2)).obj (.of (ZMod 2) (DualNumber (ZMod 2))) :=
  Multiplicative.ofAdd DualNumber.eps

/-- `1 + εE₁₂ ∈ Lie(N)`. -/
theorem uEps_mem : uEps ∈ lieAlgebra (uFun (ZMod 2)) :=
  MonoidHom.mem_ker.mpr rfl

/-- The matrix `1 + xE₁₂`. -/
private def upperUnit {R : Type} [CommRing R] (x : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, x; 0, 1]
  inv := !![1, -x; 0, 1]
  val_inv := by simp [Matrix.mul_fin_two, Matrix.one_fin_two]
  inv_val := by simp [Matrix.mul_fin_two, Matrix.one_fin_two]

private theorem map_augment_upperUnit (c : ZMod 2) :
    ((GL2 (ZMod 2)).map augment).hom
      ((glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (DualNumber (ZMod 2)))).symm
        (upperUnit (TrivSqZeroExt.inr c : DualNumber (ZMod 2)))) = 1 := by
  apply (glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2))).injective
  refine (glMat_map augment _).trans ?_
  rw [MulEquiv.apply_symm_apply]
  refine Eq.trans ?_ (Eq.symm (map_one _))
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> rfl

/-- `1 + cεE₁₂ ∈ Lie(GL₂)`. -/
private def lieOf (c : ZMod 2) : lieAlgebra (GL2 (ZMod 2)) :=
  ⟨(glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (DualNumber (ZMod 2)))).symm
    (upperUnit (TrivSqZeroExt.inr c : DualNumber (ZMod 2))),
    MonoidHom.mem_ker.mpr (map_augment_upperUnit c)⟩

private theorem lieEnt_lieOf (c : ZMod 2) (i j : Fin 2) :
    lieEnt (lieOf c) i j = if i = 0 ∧ j = 1 then c else 0 := by
  have h : lieMat (lieOf c) = upperUnit (TrivSqZeroExt.inr c : DualNumber (ZMod 2)) :=
    (glMatEquiv (ZMod 2) 2
      (CommAlgCat.of (ZMod 2) (DualNumber (ZMod 2)))).apply_symm_apply _
  unfold lieEnt
  rw [h]
  fin_cases i <;> fin_cases j <;> rfl

/-- The entries of a point of `GL₂`. -/
private def glEntries {S : CommAlgCat.{0} (ZMod 2)} (x : (GL2 (ZMod 2)).obj S) :
    Matrix (Fin 2) (Fin 2) (S : Type) :=
  Units.val (glMatEquiv (ZMod 2) 2 S x : (Matrix (Fin 2) (Fin 2) (S : Type))ˣ)

private theorem glEntries_map {R S : CommAlgCat.{0} (ZMod 2)} (φ : R ⟶ S)
    (g : (GL2 (ZMod 2)).obj R) (a b : Fin 2) :
    glEntries (((GL2 (ZMod 2)).map φ).hom g) a b = φ.hom (glEntries g a b) :=
  congrArg (fun u : (Matrix (Fin 2) (Fin 2) (S : Type))ˣ =>
    (u : Matrix (Fin 2) (Fin 2) (S : Type)) a b) (glMat_map φ g)

private theorem glEntries_mul {S : CommAlgCat.{0} (ZMod 2)} (x y : (GL2 (ZMod 2)).obj S)
    (a b : Fin 2) : glEntries (x * y) a b =
      glEntries x a 0 * glEntries y 0 b + glEntries x a 1 * glEntries y 1 b := by
  have h := congrArg (fun u : (Matrix (Fin 2) (Fin 2) (S : Type))ˣ =>
    (u : Matrix (Fin 2) (Fin 2) (S : Type)) a b) (glMat_mul x y)
  refine h.trans ?_
  change (glEntries x * glEntries y) a b = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem glEntries_ext {S : CommAlgCat.{0} (ZMod 2)} {x y : (GL2 (ZMod 2)).obj S}
    (h : ∀ a b, glEntries x a b = glEntries y a b) : x = y := by
  apply (glMatEquiv (ZMod 2) 2 S).injective
  exact Units.ext (Matrix.ext fun a b => h a b)

private theorem glEntries_torus (R : CommAlgCat.{0} (ZMod 2)) (t : Fin 2 → (R : Type)ˣ)
    (a b : Fin 2) : glEntries ((torus.ι.app R).hom t) a b =
      if a = b then ((t a : (R : Type)ˣ) : (R : Type)) else 0 := by
  refine (congrArg (fun u : (Matrix (Fin 2) (Fin 2) (R : Type))ˣ =>
    (u : Matrix (Fin 2) (Fin 2) (R : Type)) a b) (glMatEquiv_ιT (ZMod 2) R t)).trans ?_
  fin_cases a <;> fin_cases b <;> first | rfl | simp [diagT, bmat]

/-- Conjugation by a diagonal matrix, read on entries. -/
private theorem conj_eq_iff {R S D : CommAlgCat.{0} (ZMod 2)} (i : R ⟶ S) (j : D ⟶ S)
    (k : S ⟶ S) (g : (GL2 (ZMod 2)).obj R) (x : (GL2 (ZMod 2)).obj D) (d : Fin 2 → (R : Type))
    (hg : ∀ a b, glEntries g a b = if a = b then d a else 0) :
    ((GL2 (ZMod 2)).map i).hom g * ((GL2 (ZMod 2)).map j).hom x *
        (((GL2 (ZMod 2)).map i).hom g)⁻¹ =
      ((GL2 (ZMod 2)).map k).hom (((GL2 (ZMod 2)).map j).hom x) ↔
    ∀ a b, i.hom (d a) * j.hom (glEntries x a b) =
      k.hom (j.hom (glEntries x a b)) * i.hom (d b) := by
  have hl : ∀ a b, glEntries (((GL2 (ZMod 2)).map i).hom g * ((GL2 (ZMod 2)).map j).hom x) a b =
      i.hom (d a) * j.hom (glEntries x a b) := by
    refine Fin.forall_fin_two.mpr ⟨fun b => ?_, fun b => ?_⟩ <;>
    · simp only [glEntries_mul, glEntries_map, hg]
      simp
  have hr : ∀ a b, glEntries (((GL2 (ZMod 2)).map k).hom (((GL2 (ZMod 2)).map j).hom x) *
      ((GL2 (ZMod 2)).map i).hom g) a b =
      k.hom (j.hom (glEntries x a b)) * i.hom (d b) := by
    intro a
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    · simp only [glEntries_mul, glEntries_map, hg]
      simp
  rw [mul_inv_eq_iff_eq_mul]
  exact ⟨fun h a b => (hl a b).symm.trans
      ((congrArg (fun y : (GL2 (ZMod 2)).obj S => glEntries y a b) h).trans (hr a b)),
    fun h => glEntries_ext fun a b => (hl a b).trans ((h a b).trans (hr a b).symm)⟩

private theorem dual_apply {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (f : DualNumber k →ₐ[k] DualNumber R) (hf : f DualNumber.eps = DualNumber.eps)
    (y : DualNumber k) : f y = (TrivSqZeroExt.inl (algebraMap k R y.fst) +
      TrivSqZeroExt.inr (algebraMap k R y.snd) : DualNumber R) := by
  have h1 : ∀ r : k, f (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (algebraMap k R r) :=
    fun r => f.commutes r
  have h2 : ∀ s : k, f (TrivSqZeroExt.inr s) = TrivSqZeroExt.inr (algebraMap k R s) := by
    intro s
    have hs : (TrivSqZeroExt.inr s : DualNumber k) = s • DualNumber.eps :=
      TrivSqZeroExt.ext (smul_zero s : s • (0 : k) = 0).symm (mul_one s).symm
    rw [hs, map_smul, hf]
    exact TrivSqZeroExt.ext (smul_zero s : s • (0 : R) = 0)
      ((Algebra.smul_def s (1 : R)).trans (mul_one _))
  exact (congrArg f (TrivSqZeroExt.inl_fst_add_inr_snd_eq y).symm).trans
    ((map_add f _ _).trans (congrArg₂ (· + ·) (h1 _) (h2 _)))

private theorem dual_fst {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (f : DualNumber k →ₐ[k] DualNumber R) (hf : f DualNumber.eps = DualNumber.eps)
    (y : DualNumber k) : (f y).fst = algebraMap k R y.fst := by
  rw [dual_apply f hf y]
  simp

private theorem dual_snd {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (f : DualNumber k →ₐ[k] DualNumber R) (hf : f DualNumber.eps = DualNumber.eps)
    (y : DualNumber k) : (f y).snd = algebraMap k R y.snd := by
  rw [dual_apply f hf y]
  simp
  exact (Algebra.algebraMap_eq_smul_one _).symm

private theorem dual_map_fst {R : Type} [CommRing R] (s : R) (z : DualNumber R) :
    (TrivSqZeroExt.map (s • LinearMap.id (R := R) (M := R)) z).fst = z.fst :=
  TrivSqZeroExt.fst_map (s • LinearMap.id (R := R) (M := R)) z

private theorem dual_map_snd {R : Type} [CommRing R] (s : R) (z : DualNumber R) :
    (TrivSqZeroExt.map (s • LinearMap.id (R := R) (M := R)) z).snd = s * z.snd :=
  (TrivSqZeroExt.snd_map (s • LinearMap.id (R := R) (M := R)) z).trans rfl

private theorem dual_entry_iff {R : Type} [CommRing R] (s p q : R) (z w : DualNumber R)
    (h1 : w.fst = z.fst) (h2 : w.snd = s * z.snd) :
    (TrivSqZeroExt.inl p : DualNumber R) * z = w * (TrivSqZeroExt.inl q : DualNumber R) ↔
      p * z.fst = z.fst * q ∧ p * z.snd = s * z.snd * q := by
  have f1 : ((TrivSqZeroExt.inl p : DualNumber R) * z).fst = p * z.fst := by simp
  have f2 : ((TrivSqZeroExt.inl p : DualNumber R) * z).snd = p * z.snd := by simp
  have f3 : (w * (TrivSqZeroExt.inl q : DualNumber R)).fst = z.fst * q := by simp [h1]
  have f4 : (w * (TrivSqZeroExt.inl q : DualNumber R)).snd = s * z.snd * q := by
    simp [h2, mul_comm, mul_left_comm, mul_assoc]
  exact ⟨fun h => ⟨f1.symm.trans ((congrArg TrivSqZeroExt.fst h).trans f3),
      f2.symm.trans ((congrArg TrivSqZeroExt.snd h).trans f4)⟩,
    fun h => TrivSqZeroExt.ext (f1.trans (h.1.trans f3.symm)) (f2.trans (h.2.trans f4.symm))⟩

/-- The equation of a root space of `T` in `Lie(GL₂)`, read on entries. -/
private theorem conj_torus_iff (R : CommAlgCat.{0} (ZMod 2)) (t : Fin 2 → (R : Type)ˣ)
    (x : lieAlgebra (GL2 (ZMod 2))) (s : (R : Type))
    (i : (R : Type) →ₐ[ZMod 2] DualNumber (R : Type))
    (j : DualNumber (ZMod 2) →ₐ[ZMod 2] DualNumber (R : Type))
    (k : DualNumber (R : Type) →ₐ[ZMod 2] DualNumber (R : Type))
    (hi : ∀ r : (R : Type), i r = TrivSqZeroExt.inl r)
    (hj : j DualNumber.eps = DualNumber.eps)
    (hk1 : ∀ z : DualNumber (R : Type), (k z).fst = z.fst)
    (hk2 : ∀ z : DualNumber (R : Type), (k z).snd = s * z.snd) :
    ((GL2 (ZMod 2)).map (CommAlgCat.ofHom i)).hom ((torus.ι.app R).hom t) *
        ((GL2 (ZMod 2)).map (CommAlgCat.ofHom j)).hom x.1 *
        (((GL2 (ZMod 2)).map (CommAlgCat.ofHom i)).hom ((torus.ι.app R).hom t))⁻¹ =
      ((GL2 (ZMod 2)).map (CommAlgCat.ofHom k)).hom
        (((GL2 (ZMod 2)).map (CommAlgCat.ofHom j)).hom x.1) ↔
    ∀ a b : Fin 2, ((t a : (R : Type)ˣ) : (R : Type)) *
        algebraMap (ZMod 2) (R : Type) (lieEnt x a b) =
      s * algebraMap (ZMod 2) (R : Type) (lieEnt x a b) * ((t b : (R : Type)ˣ) : (R : Type)) := by
  refine (conj_eq_iff (CommAlgCat.ofHom i) (CommAlgCat.ofHom j) (CommAlgCat.ofHom k)
    ((torus.ι.app R).hom t) x.1 (fun a => ((t a : (R : Type)ˣ) : (R : Type)))
    (glEntries_torus R t)).trans (forall_congr' fun a => forall_congr' fun b => ?_)
  have main : ∀ y : DualNumber (ZMod 2),
      (i ((t a : (R : Type)ˣ) : (R : Type)) * j y =
        k (j y) * i ((t b : (R : Type)ˣ) : (R : Type)) ↔
      ((t a : (R : Type)ˣ) : (R : Type)) * algebraMap (ZMod 2) (R : Type) y.fst =
        algebraMap (ZMod 2) (R : Type) y.fst * ((t b : (R : Type)ˣ) : (R : Type)) ∧
      ((t a : (R : Type)ˣ) : (R : Type)) * algebraMap (ZMod 2) (R : Type) y.snd =
        s * algebraMap (ZMod 2) (R : Type) y.snd * ((t b : (R : Type)ˣ) : (R : Type))) := by
    intro y
    rw [hi, hi]
    refine (dual_entry_iff s _ _ (j y) (k (j y)) (hk1 _) (hk2 _)).trans ?_
    rw [dual_fst j hj y, dual_snd j hj y]
  refine (main ((lieMat x : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 2))) a b)).trans ?_
  rw [lieMat_fst]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases eq_or_ne a b with rfl | hab
  · exact mul_comm _ _
  · rw [Matrix.one_apply_ne hab, map_zero, mul_zero, zero_mul]

private theorem unit_weight {R : Type} [CommRing R] (p q : Rˣ) (n : R) :
    (p : R) * n = ((p * q⁻¹ : Rˣ) : R) * n * (q : R) := by
  rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel_right]

/-- `1 + cεE₁₂` is in the root space of `α`. -/
private theorem lieOf_mem_rootSpace (c : ZMod 2) : lieOf c ∈ torus.rootSpace alphaChar := by
  intro R t
  refine (conj_torus_iff R t (lieOf c) ((alphaChar.1 R t : (R : Type)ˣ) : (R : Type)) _ _ _
    (by intro r; rfl)
    (by first | exact DualNumber.lift_apply_eps _ | simp)
    (by intro z; exact dual_map_fst ((alphaChar.1 R t : (R : Type)ˣ) : (R : Type)) z)
    (by intro z; exact dual_map_snd ((alphaChar.1 R t : (R : Type)ˣ) : (R : Type)) z)).mpr
    fun a b => ?_
  rw [lieEnt_lieOf]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact unit_weight (R := (R : Type)) (t 0) (t 1) _
  · simp

private theorem weight_of_mem_rootSpace {x : lieAlgebra (GL2 (ZMod 2))}
    (hx : x ∈ torus.rootSpace alphaChar) (R : CommAlgCat.{0} (ZMod 2))
    (t : Fin 2 → (R : Type)ˣ) (a b : Fin 2) :
    ((t a : (R : Type)ˣ) : (R : Type)) * algebraMap (ZMod 2) (R : Type) (lieEnt x a b) =
      ((alphaChar.1 R t : (R : Type)ˣ) : (R : Type)) *
        algebraMap (ZMod 2) (R : Type) (lieEnt x a b) * ((t b : (R : Type)ˣ) : (R : Type)) :=
  (conj_torus_iff R t x ((alphaChar.1 R t : (R : Type)ˣ) : (R : Type)) _ _ _
    (by intro r; rfl)
    (by first | exact DualNumber.lift_apply_eps _ | simp)
    (by intro z; exact dual_map_fst ((alphaChar.1 R t : (R : Type)ˣ) : (R : Type)) z)
    (by intro z; exact dual_map_snd ((alphaChar.1 R t : (R : Type)ˣ) : (R : Type)) z)).mp
    (hx R t) a b

private theorem eq_zero_of_weight {F : Type} [Field F] {c n s : F} (d : Fin 2 → F)
    (h0 : c ≠ 0) (h1 : c ≠ 1) (h2 : c ≠ -1) (hd0 : d 0 = c) (hd1 : d 1 = 1) (hs : s = c)
    {i j : Fin 2} (hij : ¬(i = 0 ∧ j = 1)) (h : d i * n = s * n * d j) : n = 0 := by
  by_contra hn
  have hl : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
  rw [hs] at h
  rcases hl i with rfl | rfl <;> rcases hl j with rfl | rfl
  · rw [hd0] at h
    have e : c * n * 1 = c * n * c := by linear_combination h
    exact h1 (mul_left_cancel₀ (mul_ne_zero h0 hn) e).symm
  · exact hij ⟨rfl, rfl⟩
  · rw [hd0, hd1] at h
    have e : n * 1 = n * (c * c) := by linear_combination h
    rcases mul_self_eq_one_iff.mp (mul_left_cancel₀ hn e).symm with h' | h'
    · exact h1 h'
    · exact h2 h'
  · rw [hd1] at h
    have e : n * 1 = n * c := by linear_combination h
    exact h1 (mul_left_cancel₀ hn e).symm

/-- An element of the root space of `α` has no entries but `N₁₂`. -/
private theorem lieEnt_eq_zero_of_mem_alpha {x : lieAlgebra (GL2 (ZMod 2))}
    (hx : x ∈ torus.rootSpace alphaChar) {i j : Fin 2} (hij : ¬(i = 0 ∧ j = 1)) :
    lieEnt x i j = 0 := by
  classical
  obtain ⟨c, hc⟩ :=
    Infinite.exists_notMem_finset ({0, 1, -1} : Finset (AlgebraicClosure (ZMod 2)))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  let t : Fin 2 → (AlgebraicClosure (ZMod 2))ˣ := ![Units.mk0 c hc.1, 1]
  have h := weight_of_mem_rootSpace hx
    (CommAlgCat.of (ZMod 2) (AlgebraicClosure (ZMod 2))) t i j
  have hu : Units.mk0 c hc.1 * (1 : (AlgebraicClosure (ZMod 2))ˣ)⁻¹ = Units.mk0 c hc.1 := by
    rw [inv_one, mul_one]
  refine (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective
    (Eq.trans ?_ (map_zero _).symm)
  exact eq_zero_of_weight
    (fun a => ((t a : (AlgebraicClosure (ZMod 2))ˣ) : AlgebraicClosure (ZMod 2)))
    hc.1 hc.2.1 hc.2.2 rfl rfl (congrArg Units.val hu) hij h

/-- The basis vector `e = 1 + εE₁₂` of `g_α`. -/
def lieE : lieAlgebra (GL2 (ZMod 2)) :=
  lieOf 1

theorem lieEnt_lieE (i j : Fin 2) : lieEnt lieE i j = if i = 0 ∧ j = 1 then 1 else 0 :=
  lieEnt_lieOf 1 i j

/-- The product of `List.ofFn` over `Fin 1`. -/
theorem prod_ofFn_fin_one (c : Fin 1 → ZMod 2) :
    (List.ofFn fun i => c i • (fun _ : Fin 1 => lieE) i).prod = c 0 • lieE := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]

/-- `m(α) = 1`: `c ↦ c • (1 + εE₁₂)` is a bijection `𝔽₂ → g_α`. -/
theorem hasRootMultiplicity_alphaChar : torus.HasRootMultiplicity alphaChar 1 := by
  refine ⟨fun _ => lieE, fun c d hcd => ?_, ?_⟩
  · have h := congrArg (fun y => lieEnt y 0 1) hcd
    simp only [prod_ofFn_fin_one, lieEnt_smul, lieEnt_lieE] at h
    funext i
    fin_cases i
    simpa using h
  · ext x
    constructor
    · rintro ⟨c, rfl⟩
      beta_reduce
      rw [prod_ofFn_fin_one]
      have he : c 0 • lieE = lieOf (c 0) := by
        refine lie_ext fun i j => ?_
        rw [lieEnt_smul, lieEnt_lieE, lieEnt_lieOf]
        split_ifs
        · exact mul_one _
        · exact mul_zero _
      rw [he]
      exact lieOf_mem_rootSpace (c 0)
    · intro hx
      refine ⟨fun _ => lieEnt x 0 1, ?_⟩
      beta_reduce
      rw [prod_ofFn_fin_one]
      refine lie_ext fun i j => ?_
      rw [lieEnt_smul, lieEnt_lieE]
      split_ifs with hij
      · obtain ⟨rfl, rfl⟩ := hij
        exact mul_one _
      · rw [mul_zero, lieEnt_eq_zero_of_mem_alpha hx hij]

end AlgebraicGeometry.AffineGroupScheme.RationalCharacterExample

open AlgebraicGeometry.AffineGroupScheme.ParabolicSubgroupExample
open AlgebraicGeometry.AffineGroupScheme.ParabolicSubgroupExample.GL2Model
open AlgebraicGeometry.AffineGroupScheme.RationalCharacterExample

end
