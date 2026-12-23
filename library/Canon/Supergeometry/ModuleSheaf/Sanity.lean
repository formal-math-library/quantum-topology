/-
Tests for families of topological vector spaces over a supermanifold.
-/
import Canon.Supergeometry.ModuleSheaf
import Canon.Lemmas.Supergeometry.Calculus
import Canon.Lemmas.Supergeometry.FunctionsSheaf.Universal
import Canon.Lemmas.Supergeometry.FunctionsTopology.LocalValues
import Canon.Lemmas.Supergeometry.OddPointFamily
import Canon.Lemmas.Supergeometry.PointSupermanifold
import Canon.Models.FurtherNotions.ComplexFamilies.Universal
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Weierstrass
import Canon.Models.FurtherNotions.ComplexFamilies

/-!
# Tests for `functionsTopology` and `ModuleSheaf`

The functions on an open set form a Hausdorff topological algebra with continuous restrictions, in
which a multiple `a / (n + 1)` tends to zero, and point values are continuous. The zero family and
the two free families of rank one over `ℝ^{0|1}`, with an even and with an odd generator, are
families; in every family sections are determined by a cover, and a trivial grading forces odd
functions to act by zero. The operators out of the functions are the even global sections; only zero
reverses the gradings, and the parity of a free family is no operator, since it is not linear over
the functions. The identity and the parity, over the flip, are pullbacks, and the zero map to a
nonzero family is none; maps respect the gradings, and those over the identity are the operators.
Along every morphism the functions pull back to the functions, and pullbacks are unique up to a
unique isomorphism; in the direction in which the source prints its maps there would be none.
Multiplication by functions is a tensor product, the zero bilinear map to a nonzero family is none,
and a bilinear map passes an odd function at the cost of a sign. On the line a sequence can be
uniformly small without tending to zero. Every point has a trivialisation around it; trivialisations
respect parities and agree on the numerical values of functions, so a translation of the line is
none. The actions, operators, maps and bilinear maps respect null sequences. Functionals separate
the sections, which are complete and tend to zero if they do so near every point, or if their even
and odd parts do. Over the complexification of a supermanifold the families over supermanifolds with
complex functions are families with a square root of `-1`: the functions are a subspace of the
complex ones, bilinear maps extend to the complexifications, and tensor products and pullbacks are
the maps whose extensions are tensor products and pullbacks there.
-/

noncomputable section

section Tests

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction

universe u

namespace Supermanifold.ModuleSheafSanity

open OddPointFamily

variable {S : Supermanifold.{u}}

/-- The functions on an open set are Hausdorff. -/
theorem functions_t2Space : ∀ (N : Supermanifold.{0}) (U : Opens N.space),
    @T2Space (N.functions U) (functionsTopology N U) :=
  fun _ U => t2Space_functions U

/-- The multiples `a / (n + 1)` of a function tend to zero. -/
theorem tendsto_div_nat : ∀ (N : Supermanifold.{0}) (U : Opens N.space) (a : N.functions U),
    Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) • a) atTop (@nhds _ (functionsTopology N U) 0) := by
  intro N U a
  let _ := functionsTopology N U
  have := continuousSMul_functions U
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a

/-- The functions on an open set are a topological algebra, with continuous restrictions and
parity. -/
theorem functions_algebra {U U' : Opens S.space} (h : U ≤ U') :
    (@Continuous _ _ (@instTopologicalSpaceProd _ _ (functionsTopology S U) (functionsTopology S U))
      (functionsTopology S U) fun p : S.functions U × S.functions U => p.1 * p.2) ∧
      @Continuous _ _ (functionsTopology S U') (functionsTopology S U) (S.restrict h) ∧
      @Continuous _ _ (functionsTopology S U) (functionsTopology S U) (S.functions U).parity :=
  ⟨continuous_mul_functions U, continuous_restrict_functions h, continuous_parity_functions U⟩

/-- Every point of a supermanifold lies in the domain of a trivialisation. -/
theorem exists_mem_domain : ∀ (N : Supermanifold.{0}) (p : N.space),
    ∃ t : Trivialization N, p ∈ t.domain :=
  fun N p => N.exists_trivialization p

/-- The chart of the odd line, as a trivialisation. -/
def coordTriv : Trivialization oddLine where
  domain := ⊤
  image := ⊤
  chart := topChart
  triv W _ := topTriv W
  triv_parity W _ := topTriv_parity W
  triv_restrict _ _ h _ := topTriv_restrict h

/-- The value of each coefficient at a point is continuous in the topology of the functions. -/
theorem continuous_coefficient_value (U : Opens oddLine.space) (w : openImage U)
    (s : Finset (Fin 1)) : @Continuous _ _ (functionsTopology oddLine U) _
      fun a : oddLine.functions U => (grassmannBasis 1).repr (a.1 w) s := by
  let _ := functionsTopology oddLine U
  have hV : openImage U ≤ coordTriv.image := le_top
  have hU : chartPreimage coordTriv.chart (openImage U) ≤ U := (chartPreimage_openImage U).le
  have hi : Continuous fun a : oddLine.functions U => UniformFun.ofFun
      fun z : ({w.1} : Set (EuclideanSpace ℝ (Fin 0))) =>
        iteratedFDeriv ℝ 0 (coordTriv.coefficient hV hU s a) z.1 :=
    continuous_iff_le_induced.2 (iInf_le_of_le coordTriv (iInf_le_of_le (openImage U)
      (iInf_le_of_le hV (iInf_le_of_le hU (iInf_le_of_le s (iInf_le_of_le 0
        (iInf_le_of_le {w.1} (iInf_le_of_le isCompact_singleton
          (iInf_le_of_le (singleton_subset_iff.2 w.2) le_rfl)))))))))
  have he : Continuous fun a : oddLine.functions U =>
      iteratedFDeriv ℝ 0 (coordTriv.coefficient hV hU s a) w.1 :=
    (UniformFun.uniformContinuous_eval _
      (⟨w.1, rfl⟩ : ({w.1} : Set (EuclideanSpace ℝ (Fin 0))))).continuous.comp hi
  refine ((continuous_eval_const (![] : Fin 0 → EuclideanSpace ℝ (Fin 0))).comp he).congr
    fun a => ?_
  show coordTriv.coefficient hV hU s a w.1 = _
  refine (dif_pos w.2).trans ?_
  exact congrArg (fun v => (grassmannBasis 1).repr v s) (topTriv_apply U a w)

/-- The free family on an even generator over the odd line. -/
def evenFamily : ModuleSheaf oddLine where
  sections := Section
  module := sectionModule
  isScalarTower := isScalarTower_section
  continuous_smul U := continuous_smul_section (continuous_coefficient_value U)
  parity := evenSign
  parity_parity _ := evenSign_evenSign
  parity_smul _ := evenSign_smul
  continuous_parity := continuous_evenSign
  restrict := sectionRestrict
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  restrict_smul _ _ _ := rfl
  restrict_parity _ _ := rfl
  continuous_restrict := continuous_sectionRestrict
  glue := glue_section
  isInducing_restrict := isInducing_section

/-- The free family on an odd generator over the odd line. -/
def oddFamily : ModuleSheaf oddLine where
  sections := Section
  module := sectionModule
  isScalarTower := isScalarTower_section
  continuous_smul U := continuous_smul_section (continuous_coefficient_value U)
  parity := oddSign
  parity_parity _ := oddSign_oddSign
  parity_smul _ := oddSign_smul
  continuous_parity := continuous_oddSign
  restrict := sectionRestrict
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  restrict_smul _ _ _ := rfl
  restrict_parity _ _ := rfl
  continuous_restrict := continuous_sectionRestrict
  glue := glue_section
  isInducing_restrict := isInducing_section

/-- The zero family. -/
def zeroFamily (S : Supermanifold.{u}) : ModuleSheaf S where
  sections _ := PUnit
  continuous_smul U := by
    let _ := functionsTopology S U
    exact continuous_of_const fun _ _ => rfl
  parity _ := LinearMap.id
  parity_parity _ _ := rfl
  parity_smul _ _ _ := rfl
  continuous_parity _ := continuous_id
  restrict _ := 0
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  restrict_smul _ _ _ := rfl
  restrict_parity _ _ := rfl
  continuous_restrict _ := continuous_of_const fun _ _ => rfl
  glue _ _ _ := ⟨PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩
  isInducing_restrict _ := Topology.IsInducing.of_comp
    (g := fun _ => PUnit.unit) (continuous_of_const fun _ _ => rfl) continuous_const
    Topology.IsInducing.id

/-- The even generator. -/
def evenGen (U : Opens oddLine.space) : evenFamily.sections U :=
  fun _ => ((1, 0) : ℝ × ℝ)

/-- The odd generator. -/
def oddGen (U : Opens oddLine.space) : oddFamily.sections U :=
  fun _ => ((1, 0) : ℝ × ℝ)

theorem odd_smul_evenGen_ne_zero : odd ⊤ • evenGen ⊤ ≠ 0 := fun h => by
  have h1 : pairMul (value (odd ⊤) origin) (1, 0) = 0 := congrFun h origin
  rw [value_odd] at h1
  simp [pairMul] at h1

theorem odd_smul_oddGen_ne_zero : odd ⊤ • oddGen ⊤ ≠ 0 :=
  odd_smul_evenGen_ne_zero

/-- The functions on a supermanifold are a family, acted on by multiplication, with their own
parity, restrictions and topology. -/
theorem exists_functions_family (N : Supermanifold.{u}) :
    ∃ (V : ModuleSheaf N) (e : ∀ U, V.sections U ≃ N.functions U),
      (∀ U (a : N.functions U) x, e U (a • x) = a * e U x) ∧
      (∀ U x, e U (V.parity U x) = (N.functions U).parity (e U x)) ∧
      (∀ {U U' : Opens N.space} (h : U ≤ U') x, e U (V.restrict h x) = N.restrict h (e U' x)) ∧
      ∀ U, @Continuous _ _ _ (functionsTopology N U) (e U) ∧
        @Continuous _ _ (functionsTopology N U) _ (e U).symm :=
  ⟨functionsSheaf N, fun U => Equiv.refl (N.functions U), fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun U => by
      let _ := functionsTopology N U
      exact ⟨continuous_id, continuous_id⟩⟩

/-- A function splits into its even and its odd part. -/
theorem parts_spec {A : SuperCommAlgebra.{u}} (a : A) :
    evenPart a + oddComponent a = a ∧ A.parity (evenPart a) = evenPart a ∧
      A.parity (oddComponent a) = -oddComponent a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [evenPart, oddComponent, ← smul_add, add_add_sub_cancel, ← two_smul ℝ a, smul_smul]
    norm_num
  · rw [evenPart, map_smul, map_add, A.parity_parity, add_comm]
  · rw [oddComponent, map_smul, map_sub, A.parity_parity, ← smul_neg, neg_sub]

/-- An odd function is its own odd part. -/
theorem parts_odd : ∀ (A : SuperCommAlgebra.{0}) (a : A), A.parity a = -a →
    evenPart a = 0 ∧ oddComponent a = a := by
  intro A a h
  constructor
  · rw [evenPart, h, add_neg_cancel, smul_zero]
  · rw [oddComponent, h, sub_neg_eq_add, ← two_smul ℝ a, smul_smul]
    norm_num

/-- The flip is an involution and negates the odd generator. -/
theorem parityHom_spec :
    (parityHom oddLine).pullback ⊤ (odd ⊤) = -odd ⊤ ∧
      ∀ (V : Opens oddLine.space) a,
        (parityHom oddLine).pullback V ((parityHom oddLine).pullback V a) = a :=
  ⟨parity_odd ⊤, fun V a => (oddLine.functions V).parity_parity a⟩

/-- Sections of a family that agree on a cover are equal. -/
theorem locality (V : ModuleSheaf S) {ι : Type u} (U : ι → Opens S.space)
    (y y' : V.sections (iSup U))
    (h : ∀ i, V.restrict (le_iSup U i) y = V.restrict (le_iSup U i) y') : y = y' := by
  obtain ⟨c, -, hc⟩ := V.glue U (fun i => V.restrict (le_iSup U i) y) fun i j => by
    rw [V.restrict_restrict, V.restrict_restrict]
  exact (hc y fun _ => rfl).trans (hc y' fun i => (h i).symm).symm

/-- A family has only one section on the empty set. -/
theorem subsingleton_bot (V : ModuleSheaf S) : Subsingleton (V.sections ⊥) := by
  have h : iSup (PEmpty.elim : PEmpty.{u + 1} → Opens S.space) = ⊥ := iSup_of_empty _
  rw [← h]
  exact ⟨fun y y' => locality V _ y y' fun i => i.elim⟩

/-- Over the union of two disjoint open sets a section is a pair of sections over these. -/
theorem existsUnique_of_disjoint (V : ModuleSheaf S) {U U' : Opens S.space} (h : Disjoint U U')
    (x : V.sections U) (x' : V.sections U') : ∃! y : V.sections (U ⊔ U'),
    V.restrict le_sup_left y = x ∧ V.restrict le_sup_right y = x' := by
  have hs : ∀ {O : Opens S.space}, O ≤ ⊥ → Subsingleton (V.sections O) := fun hO => by
    rw [le_bot_iff.1 hO]
    exact subsingleton_bot V
  have key : ∀ (W : ULift.{u} Bool → Opens S.space) (O : Opens S.space) (_ : iSup W = O)
      (h : Disjoint (W ⟨true⟩) (W ⟨false⟩)) (h₁ : W ⟨true⟩ ≤ O) (h₂ : W ⟨false⟩ ≤ O)
      (x : V.sections (W ⟨true⟩)) (x' : V.sections (W ⟨false⟩)),
      ∃! y : V.sections O, V.restrict h₁ y = x ∧ V.restrict h₂ y = x' := by
    rintro W _ rfl h h₁ h₂ x x'
    let z : ∀ b, V.sections (W b) := ULift.rec (Bool.rec x' x)
    have hz : ∀ i j, V.restrict (inf_le_left : W i ⊓ W j ≤ W i) (z i) =
        V.restrict (inf_le_right : W i ⊓ W j ≤ W j) (z j) := by
      rintro ⟨_ | _⟩ ⟨_ | _⟩
      · rfl
      · exact (hs h.symm.le_bot).elim _ _
      · exact (hs h.le_bot).elim _ _
      · rfl
    obtain ⟨y, hy, hu⟩ := V.glue W z hz
    exact ⟨y, ⟨hy ⟨true⟩, hy ⟨false⟩⟩, fun y' h' => hu y' (ULift.rec (Bool.rec h'.2 h'.1))⟩
  have hW : (⨆ b : ULift.{u} Bool, cond b.down U U') = U ⊔ U' := by
    rw [iSup_ulift, iSup_bool_eq]
    rfl
  exact key _ _ hW h _ _ x x'

/-- Where the grading is trivial an odd function acts by zero. -/
theorem smul_eq_zero_of_trivial_parity : ∀ (N : Supermanifold.{0}) (V : ModuleSheaf N)
    (U : Opens N.space), (∀ x, V.parity U x = x) →
    ∀ (a : N.functions U) (x : V.sections U), (N.functions U).parity a = -a → a • x = 0 := by
  intro N V U h a x ha
  have h1 := V.parity_smul U a x
  rw [h, h, ha, neg_smul] at h1
  have h2 : (2 : ℝ) • (a • x) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h1
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- A free family of rank one: an odd function times the even generator is odd and not zero. -/
theorem exists_even_generator : ∃ (N : Supermanifold.{0}) (V : ModuleSheaf N)
    (U : Opens N.space) (a : N.functions U) (e : V.sections U),
    (N.functions U).parity a = -a ∧ V.parity U e = e ∧ V.parity U (a • e) = -(a • e) ∧
      a • e ≠ 0 := by
  refine ⟨oddLine, evenFamily, ⊤, odd ⊤, evenGen ⊤, parity_odd ⊤,
    funext fun _ => Prod.ext rfl neg_zero, ?_, odd_smul_evenGen_ne_zero⟩
  refine funext fun w => ?_
  show ((pairMul (value (odd ⊤) w) (1, 0)).1, -(pairMul (value (odd ⊤) w) (1, 0)).2) =
    -pairMul (value (odd ⊤) w) (1, 0)
  rw [value_odd]
  simp [pairMul]

/-- A free family on an odd generator: an odd function times it is even and not zero. -/
theorem exists_odd_generator : ∃ (V : ModuleSheaf oddLine) (e : V.sections ⊤),
    V.parity ⊤ e = -e ∧ V.parity ⊤ (odd ⊤ • e) = odd ⊤ • e ∧ odd ⊤ • e ≠ 0 := by
  refine ⟨oddFamily, oddGen ⊤, ?_, ?_, odd_smul_oddGen_ne_zero⟩
  · exact congrArg Neg.neg (funext fun _ => Prod.ext rfl neg_zero :
      evenSign ⊤ (oddGen ⊤) = oddGen ⊤)
  · refine funext fun w => ?_
    show -((pairMul (value (odd ⊤) w) (1, 0)).1, -(pairMul (value (odd ⊤) w) (1, 0)).2) =
      pairMul (value (odd ⊤) w) (1, 0)
    rw [value_odd]
    simp [pairMul]

/-- The parity of a free family of rank one is no operator: it is a continuous map of sheaves, but
not linear over the functions. -/
theorem not_exists_parity : ¬ ∃ L : ModuleSheaf.Operator evenFamily evenFamily,
    ∀ U x, L.app U x = evenFamily.parity U x := by
  rintro ⟨L, hL⟩
  have h := L.map_smul ⊤ (odd ⊤) (evenGen ⊤)
  rw [hL, hL] at h
  have h1 := congrArg Prod.snd (congrFun h origin)
  have hl : (evenFamily.parity ⊤ (odd ⊤ • evenGen ⊤ : evenFamily.sections ⊤)) origin =
      (0, -1) := by
    show ((pairMul (value (odd ⊤) origin) (1, 0)).1,
      -(pairMul (value (odd ⊤) origin) (1, 0)).2) = _
    rw [value_odd]
    simp [pairMul]
  have hr : (odd ⊤ • evenFamily.parity ⊤ (evenGen ⊤) : evenFamily.sections ⊤) origin =
      (0, 1) := by
    show pairMul (value (odd ⊤) origin) (1, -0) = _
    rw [value_odd]
    simp [pairMul]
  rw [hl, hr] at h1
  norm_num at h1

/-- The identity is an operator on a family on which an odd function acts nontrivially. -/
theorem exists_identity : ∃ (N : Supermanifold.{0}) (V : ModuleSheaf N)
    (L : ModuleSheaf.Operator V V) (U : Opens N.space) (a : N.functions U) (x : V.sections U),
    (∀ y, L.app U y = y) ∧ (N.functions U).parity a = -a ∧ a • x ≠ 0 :=
  ⟨oddLine, evenFamily, ModuleSheaf.Operator.id _, ⊤, odd ⊤, evenGen ⊤, fun _ => rfl,
    parity_odd ⊤, odd_smul_evenGen_ne_zero⟩

/-- An operator out of the functions is given by its value at one, which is any even global
section. -/
theorem existsUnique_operator_iff (V : ModuleSheaf S) (v : V.sections ⊤) :
    (∃! L : ModuleSheaf.Operator (functionsSheaf S) V, L.app ⊤ (1 : S.functions ⊤) = v) ↔
      V.parity ⊤ v = v :=
  ⟨fun ⟨L, hL, _⟩ => hL ▸ L.parity_one, fun hv => ⟨ModuleSheaf.smulOperator V v hv,
    ModuleSheaf.smulOperator_one hv,
      fun _ hL => ModuleSheaf.Operator.ext_one (hL.trans (ModuleSheaf.smulOperator_one hv).symm)⟩⟩

/-- Only the zero operator reverses the gradings. -/
theorem app_eq_zero_of_reverses : ∀ (N : Supermanifold.{0}) (V W : ModuleSheaf N)
    (L : ModuleSheaf.Operator V W), (∀ U x, L.app U (V.parity U x) = -W.parity U (L.app U x)) →
    ∀ U x, L.app U x = 0 := fun _ V W L h U x => by
  have h₂ : (2 : ℝ) • W.parity U (L.app U x) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero, ← h, L.map_parity]
  rw [← W.parity_parity U (L.app U x), (smul_eq_zero.1 h₂).resolve_left two_ne_zero, map_zero]

/-- The identity of a family, over the identity. -/
def idMap (V : ModuleSheaf S) : ModuleSheaf.Cohomomorphism (Hom.id S) V V where
  app U := AddMonoidHom.id (V.sections U)
  continuous _ := continuous_id
  natural _ _ := rfl
  app_smul _ _ _ := rfl
  app_parity _ _ := rfl

/-- Maps over the identity of a family on which an odd function acts nontrivially include the
identity. -/
theorem exists_identity_map : ∃ (N : Supermanifold.{0}) (V : ModuleSheaf N)
    (φ : ModuleSheaf.Cohomomorphism (Hom.id N) V V) (U : Opens N.space) (a : N.functions U)
    (x : V.sections U), (∀ y, φ.app U y = y) ∧ (N.functions U).parity a = -a ∧ a • x ≠ 0 :=
  ⟨oddLine, evenFamily, idMap _, ⊤, odd ⊤, evenGen ⊤, fun _ => rfl, parity_odd ⊤,
    odd_smul_evenGen_ne_zero⟩

/-- The components of a map over the identity. -/
def idApp {V W : ModuleSheaf S} (φ : ModuleSheaf.Cohomomorphism (Hom.id S) V W)
    (U : Opens S.space) :
    V.sections U →+ W.sections U :=
  φ.app U

/-- The components of a map over the flip. -/
def flipApp {V W : ModuleSheaf S} (φ : ModuleSheaf.Cohomomorphism (parityHom S) V W)
    (U : Opens S.space) :
    V.sections U →+ W.sections U :=
  φ.app U

/-- A map over the identity is linear over the functions. -/
theorem map_id_smul {V W : ModuleSheaf S} (φ : ModuleSheaf.Cohomomorphism (Hom.id S) V W)
    (U : Opens S.space) (a : S.functions U) (x : V.sections U) :
    idApp φ U (a • x) = a • idApp φ U x :=
  φ.app_smul U a x

/-- A map over the identity, as an operator. -/
def toOperator {V W : ModuleSheaf S} (φ : ModuleSheaf.Cohomomorphism (Hom.id S) V W) :
    ModuleSheaf.Operator V W where
  app U :=
    { toFun := idApp φ U
      map_add' := map_add (idApp φ U)
      map_smul' := fun r x => by
        show idApp φ U (r • x) = r • idApp φ U x
        rw [← algebraMap_smul (S.functions U) r x, map_id_smul]
        exact algebraMap_smul (S.functions U) r (idApp φ U x) }
  continuous := φ.continuous
  natural h x := φ.natural h x
  map_smul := map_id_smul φ
  map_parity := φ.app_parity

/-- Over the identity, the maps of families are exactly the operators. -/
theorem bijective_toOperator (V W : ModuleSheaf S) :
    Function.Bijective (toOperator (V := V) (W := W)) :=
  ⟨fun _ _ h => ModuleSheaf.Cohomomorphism.ext (funext fun U => AddMonoidHom.ext fun x =>
      DFunLike.congr_fun (congrFun (congrArg ModuleSheaf.Operator.app h) U) x),
    fun L => ⟨⟨fun U => (L.app U).toAddMonoidHom, L.continuous, L.natural, L.map_smul,
      L.map_parity⟩, rfl⟩⟩

/-- The identity exhibits a family as the pullback of itself along the identity. -/
theorem isPullback_idMap (V : ModuleSheaf S) : (idMap V).IsPullback := fun _ ψ =>
  ⟨toOperator ψ, fun _ _ => rfl, fun _ hL =>
    ModuleSheaf.Operator.ext (funext fun U => LinearMap.ext (hL U))⟩

/-- The parity of a family, over the flip. -/
def parityMap (V : ModuleSheaf S) : ModuleSheaf.Cohomomorphism (parityHom S) V V where
  app U := (V.parity U).toAddMonoidHom
  continuous U := V.continuous_parity U
  natural h x := (V.restrict_parity h x).symm
  app_smul U a x := V.parity_smul U a x
  app_parity _ _ := rfl

/-- The parity exhibits a family as the pullback of itself along the flip. -/
theorem isPullback_parityMap (V : ModuleSheaf S) : (parityMap V).IsPullback := fun W' ψ => by
  have hlin : ∀ (U : Opens S.space) (a : S.functions U) x,
      flipApp ψ U (V.parity U (a • x)) = a • flipApp ψ U (V.parity U x) := fun U a x => by
    rw [V.parity_smul]
    refine (ψ.app_smul U _ _).trans ?_
    exact congrArg (fun c : S.functions U => c • flipApp ψ U (V.parity U x))
      ((S.functions U).parity_parity a)
  let L : ModuleSheaf.Operator V W' :=
    { app := fun U =>
        { toFun := fun x => flipApp ψ U (V.parity U x)
          map_add' := fun x y => by rw [map_add, map_add]
          map_smul' := fun r x => by
            show flipApp ψ U (V.parity U (r • x)) = r • flipApp ψ U (V.parity U x)
            rw [← algebraMap_smul (S.functions U) r x, hlin]
            exact algebraMap_smul (S.functions U) r (flipApp ψ U (V.parity U x)) }
      continuous := fun U => (ψ.continuous U).comp (V.continuous_parity U)
      natural := fun h x => by
        show ψ.app _ (V.parity _ (V.restrict h x)) = _
        rw [← V.restrict_parity]
        exact ψ.natural h _
      map_smul := hlin
      map_parity := fun U x => ψ.app_parity U (V.parity U x) }
  refine ⟨L, fun U x => congrArg (ψ.app U) (V.parity_parity U x), fun L' hL' => ?_⟩
  refine ModuleSheaf.Operator.ext (funext fun U => LinearMap.ext fun x => ?_)
  exact (congrArg (L'.app U) (V.parity_parity U x)).symm.trans (hL' U _)

theorem parity_evenGen (U : Opens oddLine.space) :
    evenFamily.parity U (evenGen U) = evenGen U :=
  funext fun _ => Prod.ext rfl neg_zero

/-- Maps respect the gradings: none over the identity carries the even generator to the odd one. -/
theorem not_exists_even_to_odd :
    ¬∃ φ : ModuleSheaf.Cohomomorphism (Hom.id oddLine) evenFamily oddFamily,
    φ.app ⊤ (evenGen ⊤) = oddGen ⊤ := by
  rintro ⟨φ, hφ⟩
  have h := φ.app_parity ⊤ (evenGen ⊤)
  rw [parity_evenGen, hφ] at h
  have h1 : (1 : ℝ) = -1 := (congrArg (fun v => (v origin).1) h).trans (by
    show (-(evenSign ⊤ (oddGen ⊤) origin)).1 = -1
    rfl)
  norm_num at h1

/-- The zero map to a family with a section other than zero is no pullback. -/
theorem zero_not_isPullback : ∀ (N : Supermanifold.{0}) (V W : ModuleSheaf N)
    (φ : ModuleSheaf.Cohomomorphism (Hom.id N) V W), (∀ U x, φ.app U x = 0) → φ.IsPullback →
    ∀ (U : Opens N.space) (x : W.sections U), x = 0 := by
  intro N V W φ hφ hP U x
  let Z : ModuleSheaf.Operator W W :=
    { app := fun _ => 0
      continuous := fun _ => continuous_const
      natural := fun h x => by simp
      map_smul := fun U a y => (smul_zero a).symm
      map_parity := fun U y => (map_zero (W.parity U)).symm }
  obtain ⟨L, -, hu⟩ := hP W φ
  have h1 := hu (ModuleSheaf.Operator.id W) fun _ _ => rfl
  have h2 := hu Z fun U x => (hφ U x).symm
  exact congrArg (fun T : ModuleSheaf.Operator W W => T.app U x) (h1.trans h2.symm)

/-- The comparison maps of a pullback are the maps of families over the identity. -/
theorem isPullback_iff {T : Supermanifold.{u}} {f : Hom T S} {V : ModuleSheaf S} {W : ModuleSheaf T}
    (φ : ModuleSheaf.Cohomomorphism f V W) : φ.IsPullback ↔
      ∀ (W' : ModuleSheaf T) (ψ : ModuleSheaf.Cohomomorphism f V W'),
        ∃! M : ModuleSheaf.Cohomomorphism (Hom.id T) W W',
          ∀ U x, idApp M _ (φ.app U x) = ψ.app U x :=
  forall₂_congr fun W' _ => (bijective_toOperator W W').existsUnique_iff

/-- Along every morphism, the functions on its source are the pullback of those on its target, by
the pullback of functions. -/
theorem exists_isPullback_functions : ∀ (S T : Supermanifold.{0}) (f : Hom T S),
    ∃ (V : ModuleSheaf S) (W : ModuleSheaf T) (φ : ModuleSheaf.Cohomomorphism f V W)
      (e : ∀ U, V.sections U ≃ₗ[S.functions U] S.functions U)
      (e' : ∀ U, W.sections U ≃ₗ[T.functions U] T.functions U),
      φ.IsPullback ∧ (∀ U x, e U (V.parity U x) = (S.functions U).parity (e U x)) ∧
        (∀ U x, e' U (W.parity U x) = (T.functions U).parity (e' U x)) ∧
        ∀ U x, e' _ (φ.app U x) = f.pullback U (e U x) :=
  fun S T f => ⟨functionsSheaf S, functionsSheaf T, pullbackMap f,
    fun U => .refl (S.functions U) (S.functions U), fun U => .refl (T.functions U) (T.functions U),
    isPullback_pullbackMap f, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Two pullbacks of a family are isomorphic, by exactly one operator that is compatible with the
pullback of sections. -/
theorem existsUnique_operator_of_isPullback {T : Supermanifold.{u}} {f : Hom T S}
    {V : ModuleSheaf S} {W W' : ModuleSheaf T}
    (φ : ModuleSheaf.Cohomomorphism f V W) (φ' : ModuleSheaf.Cohomomorphism f V W')
    (h : φ.IsPullback) (h' : φ'.IsPullback) : ∃! L : ModuleSheaf.Operator W W',
      (∀ U x, L.app _ (φ.app U x) = φ'.app U x) ∧ ∀ U, Function.Bijective (L.app U) := by
  obtain ⟨L, hL, hu⟩ := h W' φ'
  obtain ⟨L', hL', -⟩ := h' W φ
  have h₁ : L'.comp L = .id W := (h W φ).unique
    (fun U x => (congrArg (L'.app _) (hL U x)).trans (hL' U x)) fun _ _ => rfl
  have h₂ : L.comp L' = .id W' := (h' W' φ').unique
    (fun U x => (congrArg (L.app _) (hL' U x)).trans (hL U x)) fun _ _ => rfl
  refine ⟨L, ⟨hL, fun U => Function.bijective_iff_has_inverse.2
    ⟨L'.app U, fun x => ?_, fun x => ?_⟩⟩, fun M hM => hu M hM.1⟩
  · exact congrArg (fun M : ModuleSheaf.Operator W W => M.app U x) h₁
  · exact congrArg (fun M : ModuleSheaf.Operator W' W' => M.app U x) h₂

/-- Example: the functions on the odd line are the pullback of the numbers along the map to the
point, and not every function is pulled back from a number. -/
theorem exists_isPullback_not_surjective : ∃ (S T : Supermanifold.{0}) (f : Hom T S)
    (V : ModuleSheaf S) (W : ModuleSheaf T) (φ : ModuleSheaf.Cohomomorphism f V W), φ.IsPullback ∧
      ¬ Function.Surjective (φ.app ⊤) := by
  refine ⟨pointSupermanifold, oddLine, toPoint oddLine, _, _, pullbackMap _,
    isPullback_pullbackMap _, fun h => ?_⟩
  obtain ⟨a, ha⟩ := h (odd ⊤)
  have h₁ : algebraMap ℝ (oddLine.functions ⊤) (pointValue a) = odd ⊤ := ha
  have h₂ := congrArg (fun g => (value g origin).2) h₁
  simp only [value_algebraMap, value_odd] at h₂
  exact zero_ne_one h₂

/-- In the other direction, from the sections over preimages, the numbers at a point are no pullback
of a family: over the inclusion of the point in the odd line there is only the zero map. -/
theorem eq_zero_of_preimage (f : Hom pointSupermanifold oddLine)
    (φ : pointSupermanifold.functions (Opens.comap f.toContinuousMap ⊤) →+ evenFamily.sections ⊤)
    (hs : ∀ a x, φ (f.pullback ⊤ a * x) = a • φ x)
    (hp : ∀ x, φ ((pointSupermanifold.functions _).parity x) = evenFamily.parity ⊤ (φ x)) :
    φ = 0 := by
  have e (x : pointSupermanifold.functions (Opens.comap f.toContinuousMap ⊤)) :
      (pointSupermanifold.functions _).parity x = x := by
    rw [eq_algebraMap_pointValue x, AlgEquiv.commutes]
  have h₀ : f.pullback ⊤ (odd ⊤) = 0 := by
    have h := (f.pullback ⊤).map_parity (odd ⊤)
    rw [parity_odd, map_neg, e, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  refine AddMonoidHom.ext fun x => funext fun w => ?_
  have h₁ : pairMul (value (odd ⊤) w) (φ x w) = 0 := by
    have h := hs (odd ⊤) x
    rw [h₀, zero_mul, map_zero] at h
    exact (congrFun h w).symm
  have h₂ : (φ x w).2 = -(φ x w).2 :=
    congrArg Prod.snd (congrFun ((congrArg φ (e x)).symm.trans (hp x)) w)
  rw [value_odd] at h₁
  exact Prod.ext (show (φ x w).1 = 0 by simpa [pairMul] using congrArg Prod.snd h₁)
    (self_eq_neg.1 h₂)

/-- Multiplication of pairs. -/
def pairProduct (U : Opens oddLine.space) : Section U →ₗ[ℝ] Section U →ₗ[ℝ] Section U :=
  LinearMap.mk₂ ℝ (fun x y w => pairMul (x w) (y w))
    (fun x x' y => funext fun w => by
      simp only [pairMul, Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> ring)
    (fun r x y => funext fun w => by
      simp only [pairMul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul,
        Prod.mk.injEq]
      constructor <;> ring)
    (fun x y y' => funext fun w => by
      simp only [pairMul, Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> ring)
    (fun r x y => funext fun w => by
      simp only [pairMul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul,
        Prod.mk.injEq]
      constructor <;> ring)

theorem value_evenPart {U : Opens oddLine.space} (a : oddLine.functions U) (w : openImage U) :
    value (evenPart a) w = ((value a w).1, 0) := by
  rw [evenPart, Algebra.smul_def, value_mul, value_algebraMap, value_add, Pi.add_apply,
    value_parity]
  simp [pairMul]
  ring

theorem value_oddComponent {U : Opens oddLine.space} (a : oddLine.functions U) (w : openImage U) :
    value (oddComponent a) w = (0, (value a w).2) := by
  have h : value (evenPart a) w + value (oddComponent a) w = value a w := by
    rw [← Pi.add_apply, ← value_add, (parts_spec a).1]
  rw [value_evenPart] at h
  exact Prod.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h)

/-- Multiplication by functions on the free family with an even generator. -/
def mulMap : ModuleSheaf.Bilinear evenFamily evenFamily evenFamily where
  app := pairProduct
  continuous U := continuous_pi fun w => by
    have h1 : Continuous fun p : Section U × Section U => p.1 w :=
      (continuous_apply w).comp continuous_fst
    have h2 : Continuous fun p : Section U × Section U => p.2 w :=
      (continuous_apply w).comp continuous_snd
    exact (h1.fst.mul h2.fst).prodMk ((h1.fst.mul h2.snd).add (h1.snd.mul h2.fst))
  natural _ _ _ := rfl
  app_smul_left U a x y := funext fun w => by
    show pairMul (pairMul (value a w) (x w)) (y w) = pairMul (value a w) (pairMul (x w) (y w))
    simp only [pairMul, Prod.mk.injEq]
    constructor <;> ring
  app_smul_right U a x y := funext fun w => by
    show pairMul (x w) (pairMul (value a w) (y w)) =
      pairMul (value (evenPart a) w) (pairMul (x w) (y w)) +
        pairMul (value (oddComponent a) w) (pairMul ((x w).1, -(x w).2) (y w))
    rw [value_evenPart, value_oddComponent]
    simp only [pairMul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  app_parity U x y := funext fun w => Prod.ext rfl (by
    show -(pairMul (x w) (y w)).2 = (pairMul ((x w).1, -(x w).2) ((y w).1, -(y w).2)).2
    simp only [pairMul]
    ring)

theorem mulMap_evenGen (U : Opens oddLine.space) (y : Section U) :
    mulMap.app U (evenGen U) y = y :=
  funext fun w => by
    show pairMul (1, 0) (y w) = y w
    simp [pairMul]

/-- Each pair of numbers is the value of a function times the generator. -/
theorem exists_smul_evenGen (U : Opens oddLine.space) (x : evenFamily.sections U) :
    ∃ f : oddLine.functions U, f • evenGen U = x := by
  by_cases h : Nonempty (openImage U)
  · obtain ⟨w₀⟩ := h
    refine ⟨algebraMap ℝ _ (x w₀).1 + (x w₀).2 • odd U, funext fun w => ?_⟩
    obtain rfl : w = w₀ := Subtype.ext (WithLp.ofLp_injective 2 (funext fun i => i.elim0))
    show pairMul (value _ w) (1, 0) = x w
    rw [value_add, Pi.add_apply, value_algebraMap, Algebra.smul_def, value_mul, value_algebraMap,
      value_odd]
    simp [pairMul]
  · exact ⟨0, funext fun w => (h ⟨w⟩).elim⟩

/-- Multiplication by functions exhibits a free family as its tensor product with the functions:
every balanced bilinear map is determined by its values at the generator. -/
theorem isTensor_mulMap : mulMap.IsTensor := fun W' b => by
  have hb : ∀ U (a : oddLine.functions U) y, b.app U (evenGen U) (a • y) =
      a • b.app U (evenGen U) y := fun U a y => by
    refine (b.app_smul_right U a (evenGen U) y).trans ?_
    rw [parity_evenGen, ← add_smul, (parts_spec a).1]
  let L : ModuleSheaf.Operator evenFamily W' :=
    { app := fun U => b.app U (evenGen U)
      continuous := fun U => (b.continuous U).comp (continuous_const.prodMk continuous_id)
      natural := fun {U U'} h y =>
        (congrArg (fun o => b.app U o (evenFamily.restrict h y))
          (rfl : evenFamily.restrict h (evenGen U') = evenGen U)).symm.trans
            (b.natural h (evenGen U') y)
      map_smul := hb
      map_parity := fun U y => by rw [b.app_parity, parity_evenGen] }
  refine ⟨L, fun U x y => ?_, fun L' hL' => ?_⟩
  · obtain ⟨f, rfl⟩ := exists_smul_evenGen U x
    rw [mulMap.app_smul_left]
    refine (congrArg (fun z : evenFamily.sections U => L.app U (f • z))
      (mulMap_evenGen U y)).trans ?_
    rw [b.app_smul_left]
    exact hb U f y
  · refine ModuleSheaf.Operator.ext (funext fun U => LinearMap.ext fun y => ?_)
    exact (congrArg (L'.app U) (mulMap_evenGen U y)).symm.trans (hL' U _ y)

/-- So are those of a tensor product. -/
theorem isTensor_iff {V V' W : ModuleSheaf S} (m : ModuleSheaf.Bilinear V V' W) : m.IsTensor ↔
    ∀ (W' : ModuleSheaf S) (b : ModuleSheaf.Bilinear V V' W'),
      ∃! M : ModuleSheaf.Cohomomorphism (Hom.id S) W W',
        ∀ U x y, idApp M U (m.app U x y) = b.app U x y :=
  forall₂_congr fun W' _ => (bijective_toOperator W W').existsUnique_iff

/-- The zero bilinear map to a family with a section other than zero is no tensor product. -/
theorem zero_not_isTensor : ∀ (N : Supermanifold.{0}) (V V' W : ModuleSheaf N)
    (m : ModuleSheaf.Bilinear V V' W), (∀ U x y, m.app U x y = 0) → m.IsTensor →
    ∀ (U : Opens N.space) (z : W.sections U), z = 0 := by
  intro N V V' W m hm hT U z
  let Z : ModuleSheaf.Operator W W :=
    { app := fun _ => 0
      continuous := fun _ => continuous_const
      natural := fun h x => by simp
      map_smul := fun U a y => (smul_zero a).symm
      map_parity := fun U y => (map_zero (W.parity U)).symm }
  obtain ⟨L, -, hu⟩ := hT W m
  have h1 := hu (ModuleSheaf.Operator.id W) fun _ _ _ => rfl
  have h2 := hu Z fun U x y => (hm U x y).symm
  exact congrArg (fun T : ModuleSheaf.Operator W W => T.app U z) (h1.trans h2.symm)

/-- Multiplication of an odd generator by functions from the right. -/
def rightMap : ModuleSheaf.Bilinear oddFamily evenFamily oddFamily where
  app U := (pairProduct U).compl₂ (evenSign U)
  continuous U := (mulMap.continuous U).comp
    (continuous_fst.prodMk ((continuous_evenSign U).comp continuous_snd))
  natural _ _ _ := rfl
  app_smul_left U a x y := mulMap.app_smul_left U a x (evenSign U y)
  app_smul_right U a x y := funext fun w => by
    show pairMul (x w) ((pairMul (value a w) (y w)).1, -(pairMul (value a w) (y w)).2) =
      pairMul (value (evenPart a) w) (pairMul (x w) ((y w).1, -(y w).2)) +
        pairMul (value (oddComponent a) w)
          (pairMul (-((x w).1, -(x w).2)) ((y w).1, -(y w).2))
    rw [value_evenPart, value_oddComponent]
    simp only [pairMul, Prod.neg_mk, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  app_parity U x y := funext fun w => by
    show -((pairMul (x w) ((y w).1, -(y w).2)).1, -(pairMul (x w) ((y w).1, -(y w).2)).2) =
      pairMul (-((x w).1, -(x w).2)) ((y w).1, -(-(y w).2))
    simp only [pairMul, Prod.neg_mk, Prod.mk.injEq]
    constructor <;> ring

/-- An odd element passes an odd function at the cost of a sign, and the parities add. -/
theorem exists_sign_rule : ∃ (N : Supermanifold.{0}) (V V' W : ModuleSheaf N)
    (b : ModuleSheaf.Bilinear V V' W) (U : Opens N.space) (a : N.functions U)
    (x : V.sections U) (y : V'.sections U),
    (N.functions U).parity a = -a ∧ V.parity U x = -x ∧ V'.parity U y = y ∧
      W.parity U (b.app U x y) = -b.app U x y ∧
      b.app U x (a • y) = -(a • b.app U x y) ∧ a • b.app U x y ≠ 0 := by
  have hb : rightMap.app ⊤ (oddGen ⊤) (evenGen ⊤) = oddGen ⊤ := funext fun w => by
    show pairMul (1, 0) (1, -0) = (1, 0)
    simp [pairMul]
  have hx : oddFamily.parity ⊤ (oddGen ⊤) = -oddGen ⊤ :=
    congrArg Neg.neg (funext fun _ => Prod.ext rfl neg_zero :
      evenSign ⊤ (oddGen ⊤) = oddGen ⊤)
  refine ⟨oddLine, oddFamily, evenFamily, oddFamily, rightMap, ⊤, odd ⊤, oddGen ⊤,
    evenGen ⊤, parity_odd ⊤, hx, parity_evenGen ⊤, ?_, ?_, ?_⟩
  · rw [hb]
    exact hx
  · refine funext fun w => ?_
    show pairMul (1, 0) ((pairMul (value (odd ⊤) w) (1, 0)).1,
        -(pairMul (value (odd ⊤) w) (1, 0)).2) =
      -pairMul (value (odd ⊤) w) (pairMul (1, 0) (1, -0))
    rw [value_odd]
    simp [pairMul]
  · rw [hb]
    exact odd_smul_oddGen_ne_zero

/-- The parity of the free family is no map over the identity. -/
theorem parity_not_map : ¬ ∃ φ : ModuleSheaf.Cohomomorphism (Hom.id oddLine) evenFamily evenFamily,
    ∀ x, φ.app ⊤ x = evenFamily.parity ⊤ x := by
  rintro ⟨φ, hφ⟩
  have h : evenFamily.parity ⊤ (odd ⊤ • evenGen ⊤) = odd ⊤ • evenFamily.parity ⊤ (evenGen ⊤) := by
    refine (hφ _).symm.trans ((map_id_smul φ ⊤ _ _).trans ?_)
    exact congrArg (fun z : evenFamily.sections ⊤ => odd ⊤ • z) (hφ _)
  rw [evenFamily.parity_smul, parity_evenGen, parity_odd, neg_smul] at h
  have h2 : (2 : ℝ) • (odd ⊤ • evenGen ⊤) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.1 h
  exact odd_smul_evenGen_ne_zero ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Multiplication without the sign is no bilinear map out of the family with an odd generator. -/
theorem unsigned_not_bilinear : ¬ ∃ b : ModuleSheaf.Bilinear oddFamily evenFamily oddFamily,
    ∀ x y, b.app ⊤ x y = pairProduct ⊤ x y := by
  rintro ⟨b, hb⟩
  have h := b.app_smul_right ⊤ (odd ⊤) (oddGen ⊤) (evenGen ⊤)
  rw [(parts_odd _ _ (parity_odd ⊤)).1, (parts_odd _ _ (parity_odd ⊤)).2, zero_smul, zero_add,
    hb, hb] at h
  have h1 : pairMul (1, 0) (pairMul (value (odd ⊤) origin) (1, 0)) =
      pairMul (value (odd ⊤) origin) (pairMul (-((1 : ℝ), -(0 : ℝ))) (1, 0)) := congrFun h origin
  rw [value_odd] at h1
  simp [pairMul] at h1
  norm_num at h1

/-- Multiplying a null sequence of sections by a function gives a null sequence. -/
theorem tendsto_smul_zero : ∀ (N : Supermanifold.{0}) (V : ModuleSheaf N) (U : Opens N.space)
    (a : N.functions U) (x : ℕ → V.sections U), Tendsto x atTop (𝓝 0) →
    Tendsto (fun n => a • x n) atTop (𝓝 0) := by
  intro N V U a x hx
  let _ := functionsTopology N U
  have h := ((V.continuous_smul U).tendsto (a, 0)).comp
    ((tendsto_const_nhds (x := a)).prodMk_nhds hx)
  rw [smul_zero] at h
  exact h

/-- Functions and sections that tend to zero together, over any filter, have products that tend to
zero: the action is continuous in both arguments at once. -/
theorem tendsto_smul_zero_both : ∀ (N : Supermanifold.{0}) (V : ModuleSheaf N) (U : Opens N.space)
    {ι : Type} (l : Filter ι) (a : ι → N.functions U) (x : ι → V.sections U),
    Tendsto a l (@nhds _ (functionsTopology N U) 0) → Tendsto x l (𝓝 0) →
    Tendsto (fun i => a i • x i) l (𝓝 0) := by
  intro N V U ι l a x ha hx
  let _ := functionsTopology N U
  have h := ((V.continuous_smul U).tendsto (0, 0)).comp (ha.prodMk_nhds hx)
  rwa [smul_zero] at h

/-- The sections are the topological direct sum of the even and the odd ones: a sequence tends to
zero if and only if its even and its odd parts do. -/
theorem tendsto_zero_iff_parts : ∀ (N : Supermanifold.{0}) (V : ModuleSheaf N) (U : Opens N.space)
    (x : ℕ → V.sections U), Tendsto x atTop (𝓝 0) ↔
    Tendsto (fun n => (2⁻¹ : ℝ) • (x n + V.parity U (x n))) atTop (𝓝 0) ∧
      Tendsto (fun n => (2⁻¹ : ℝ) • (x n - V.parity U (x n))) atTop (𝓝 0) := by
  refine fun N V U x => ⟨fun h => ?_, fun h => ?_⟩
  · have hp := ((V.continuous_parity U).tendsto 0).comp h
    rw [map_zero] at hp
    exact ⟨by simpa using (h.add hp).const_smul (2⁻¹ : ℝ),
      by simpa using (h.sub hp).const_smul (2⁻¹ : ℝ)⟩
  · have hs := h.1.add h.2
    rw [add_zero] at hs
    refine hs.congr fun n => ?_
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ (x n), smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]

/-- Maps of families carry null sequences to null sequences. -/
theorem map_tendsto_zero : ∀ (N : Supermanifold.{0}) (V W : ModuleSheaf N)
    (φ : ModuleSheaf.Cohomomorphism (Hom.id N) V W) (U : Opens N.space) (x : ℕ → V.sections U),
    Tendsto x atTop (𝓝 0) → Tendsto (fun n => φ.app U (x n)) atTop (𝓝 0) := by
  intro N V W φ U x hx
  have h := ((φ.continuous U).tendsto 0).comp hx
  rwa [map_zero] at h

/-- Operators carry null sequences to null sequences. -/
theorem operator_tendsto_zero : ∀ (N : Supermanifold.{0}) (V W : ModuleSheaf N)
    (L : ModuleSheaf.Operator V W) (U : Opens N.space) (x : ℕ → V.sections U),
    Tendsto x atTop (𝓝 0) → Tendsto (fun n => L.app U (x n)) atTop (𝓝 0) :=
  fun _ _ _ L U _ hx => map_zero (L.app U) ▸ ((L.continuous U).tendsto 0).comp hx

/-- A bilinear map carries a null sequence in the first argument to a null sequence. -/
theorem bilinear_tendsto_zero : ∀ (N : Supermanifold.{0}) (V V' W : ModuleSheaf N)
    (b : ModuleSheaf.Bilinear V V' W) (U : Opens N.space) (x : ℕ → V.sections U)
    (y : V'.sections U), Tendsto x atTop (𝓝 0) →
    Tendsto (fun n => b.app U (x n) y) atTop (𝓝 0) := by
  intro N V V' W b U x y hx
  have h := ((b.continuous U).tendsto (0, y)).comp (hx.prodMk_nhds (tendsto_const_nhds (x := y)))
  rw [map_zero, LinearMap.zero_apply] at h
  exact h

/-- A bilinear map is continuous in both arguments at once: it carries two null families of
sections, over any filter, to a null family. -/
theorem bilinear_tendsto_zero_both : ∀ (N : Supermanifold.{0}) (V V' W : ModuleSheaf N)
    (b : ModuleSheaf.Bilinear V V' W) (U : Opens N.space) {ι : Type} (l : Filter ι)
    (x : ι → V.sections U) (y : ι → V'.sections U), Tendsto x l (𝓝 0) → Tendsto y l (𝓝 0) →
    Tendsto (fun i => b.app U (x i) (y i)) l (𝓝 0) := by
  intro N V V' W b U ι l x y hx hy
  have h := ((b.continuous U).tendsto (0, 0)).comp (hx.prodMk_nhds hy)
  rwa [map_zero] at h

/-- A bilinear map to a family with a trivial grading vanishes on an even and an odd section. -/
theorem bilinear_eq_zero : ∀ (N : Supermanifold.{0}) (V V' W : ModuleSheaf N)
    (b : ModuleSheaf.Bilinear V V' W) (U : Opens N.space), (∀ z, W.parity U z = z) →
    ∀ x y, V.parity U x = x → V'.parity U y = -y → b.app U x y = 0 := by
  intro N V V' W b U hW x y hx hy
  have h := b.app_parity U x y
  rw [hW, hx, hy, map_neg] at h
  exact (smul_eq_zero.1 ((two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.1 h))).resolve_left
    two_ne_zero

/-- Continuous functionals separate the sections of a family. -/
theorem exists_functional_ne_zero : ∀ (N : Supermanifold.{0}) (V : ModuleSheaf N)
    (U : Opens N.space) (x : V.sections U), x ≠ 0 → ∃ f : V.sections U →L[ℝ] ℝ, f x ≠ 0 :=
  fun _ _ _ _ => SeparatingDual.exists_ne_zero

/-- The polynomials, with uniform convergence on the unit interval, are the sections of no family:
the square root is a limit of polynomials. -/
theorem isEmpty_polynomial_sections : ∀ (N : Supermanifold.{0}) (V : ModuleSheaf N)
    (U : Opens N.space), IsEmpty (V.sections U ≃L[ℝ] polynomialFunctions (Icc (0 : ℝ) 1)) := by
  refine fun N V U => ⟨fun e => ?_⟩
  have hc := (completeSpace_coe_iff_isComplete.1
    ((completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).1 inferInstance)).isClosed
  have h : polynomialFunctions (Icc (0 : ℝ) 1) = ⊤ := SetLike.coe_injective
    (hc.closure_eq.symm.trans (congrArg SetLike.coe (polynomialFunctions_closure_eq_top 0 1)))
  obtain ⟨p, -, hp⟩ : (⟨fun x => √x.1, by fun_prop⟩ : C(Icc (0 : ℝ) 1, ℝ)) ∈
    polynomialFunctions (Icc (0 : ℝ) 1) := h ▸ Algebra.mem_top
  have key : p ^ 2 = Polynomial.X :=
    Polynomial.eq_of_infinite_eval_eq _ _ ((Icc_infinite zero_lt_one).mono fun x hx => by
      have := DFunLike.congr_fun hp ⟨x, hx⟩
      simp at this
      simp [this, Real.sq_sqrt hx.1])
  have := congrArg Polynomial.natDegree key
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at this
  omega

/-- Whether sections tend to zero is a local question. -/
theorem tendsto_zero_iff_locally (V : ModuleSheaf S) {U : Opens S.space} (x : ℕ → V.sections U) :
    Tendsto x atTop (𝓝 0) ↔ ∀ p ∈ U, ∃ (W : Opens S.space) (h : W ≤ U), p ∈ W ∧
      Tendsto (fun n => V.restrict h (x n)) atTop (𝓝 0) := by
  refine ⟨fun h p hp => ⟨U, le_rfl, hp, ?_⟩, fun h => ?_⟩
  · exact map_zero (V.restrict le_rfl) ▸ ((V.continuous_restrict le_rfl).tendsto 0).comp h
  · choose W hW hp h using h
    have e : (⨆ p : U, W p p.2) = U :=
      le_antisymm (iSup_le fun p => hW _ _) fun p hp' => Opens.mem_iSup.2 ⟨⟨p, hp'⟩, hp p hp'⟩
    have h' : Tendsto (fun n => V.restrict e.le (x n)) atTop (𝓝 0) := by
      rw [(V.isInducing_restrict _).tendsto_nhds_iff, tendsto_pi_nhds]
      simpa [Function.comp_def, V.restrict_restrict] using fun p hp => h p hp
    simpa [Function.comp_def, V.restrict_restrict, V.restrict_refl] using
      ((V.continuous_restrict e.ge).tendsto 0).comp h'

/-- The product of two generators is even. -/
theorem involute_twoForm :
    CliffordAlgebra.involute (grassmannBasis 2 Finset.univ) = grassmannBasis 2 Finset.univ := by
  have hc : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
  rw [grassmannBasis, ExteriorAlgebra.basis_apply_ofCard _ hc, ExteriorAlgebra.ιMulti_family,
    ExteriorAlgebra.ιMulti_apply]
  simp [List.ofFn_succ]

/-- A product of `k` generators has the parity of `k`. -/
theorem involute_ofFn {k : ℕ} (g : Fin k → Fin 2 → ℝ) :
    CliffordAlgebra.involute (List.ofFn fun i => ExteriorAlgebra.ι ℝ (g i)).prod =
      (-1 : ℝ) ^ k • (List.ofFn fun i => ExteriorAlgebra.ι ℝ (g i)).prod := by
  have h := CliffordAlgebra.involute_prod_map_ι (Q := (0 : QuadraticForm ℝ (Fin 2 → ℝ)))
    (List.ofFn g)
  rw [List.map_ofFn, List.length_ofFn] at h
  exact h

/-- An odd element of the exterior algebra on two generators has no coefficient at their
product. -/
theorem repr_univ_of_odd (c : ExteriorAlgebra ℝ (Fin 2 → ℝ))
    (hc : CliffordAlgebra.involute c = -c) : (grassmannBasis 2).repr c Finset.univ = 0 := by
  have hs : ∀ v, (grassmannBasis 2).repr (CliffordAlgebra.involute (grassmannBasis 2 v))
      Finset.univ = if v = Finset.univ then 1 else 0 := fun v => by
    split
    next hv => rw [hv, involute_twoForm, Module.Basis.repr_self, Finsupp.single_eq_same]
    next hv =>
      have hi : CliffordAlgebra.involute (grassmannBasis 2 v) =
          (-1 : ℝ) ^ v.card • grassmannBasis 2 v := by
        rw [grassmannBasis, ExteriorAlgebra.basis_apply_ofCard _ rfl,
          ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
        exact involute_ofFn _
      rw [hi, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (Ne.symm hv), smul_zero]
  have e : (grassmannBasis 2).repr (CliffordAlgebra.involute c) Finset.univ =
      (grassmannBasis 2).repr c Finset.univ := by
    conv_lhs => rw [← (grassmannBasis 2).sum_repr c]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, hs, smul_eq_mul]
    simp
  rw [hc, map_neg, Finsupp.neg_apply] at e
  linarith

/-- In every chart of a supermanifold with two odd directions an odd function has no coefficient
at the product of the generators. -/
theorem coefficient_univ_of_odd : ∀ (t : Trivialization (superDomain 0 2 ⊤))
    (V : Opens (EuclideanSpace ℝ (Fin 0))) (hV : V ≤ t.image)
    (a : (superDomain 0 2 ⊤).functions (chartPreimage t.chart V)),
    ((superDomain 0 2 ⊤).functions _).parity a = -a →
    ∀ z, t.coefficient hV le_rfl Finset.univ a z = 0 := by
  intro t V hV a ha z
  unfold Trivialization.coefficient
  split
  next hz =>
    rw [(superDomain 0 2 ⊤).restrict_refl]
    have h := congrFun (t.triv_parity V hV a) ⟨z, hz⟩
    rw [ha, map_neg] at h
    exact repr_univ_of_odd _ h.symm
  next => rfl

/-- The line `ℝ^{1|0}`. -/
abbrev line : Supermanifold.{0} := superDomain 1 0 ⊤

/-- The chart of the line, as a trivialisation. -/
def lineTriv : Trivialization line where
  domain := ⊤
  image := ⊤
  chart := topChart
  triv W _ := topTriv W
  triv_parity W _ := topTriv_parity W
  triv_restrict _ _ h _ := topTriv_restrict h

/-- A smooth function of the coordinate, as a function on the line. -/
def ofSmooth (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : line.functions ⊤ :=
  ⟨fun z => algebraMap ℝ _ (g (z.1 0)), fun s => by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    exact ((hg.comp (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
      ).contMDiff.comp contMDiff_subtype_val).mul contMDiff_const⟩

theorem coefficient_ofSmooth (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (z : EuclideanSpace ℝ (Fin 1)) :
    lineTriv.coefficient le_top le_top ∅ (V := ⊤) (ofSmooth g hg) z = g (z 0) := by
  refine (dif_pos (show z ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) from trivial)).trans ?_
  show (grassmannBasis 0).repr (algebraMap ℝ _ (g (z 0))) ∅ = g (z 0)
  have hb : grassmannBasis 0 ∅ = 1 := by
    rw [grassmannBasis, ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty),
      ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_zero_apply]
  rw [Algebra.algebraMap_eq_smul_one, ← hb, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The coefficient of the empty product of generators is the image under the augmentation. -/
theorem repr_empty {q : ℕ} (x : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    (grassmannBasis q).repr x ∅ = ExteriorAlgebra.algebraMapInv x := by
  have h : (Finsupp.lapply ∅).comp (grassmannBasis q).repr.toLinearMap =
      (ExteriorAlgebra.algebraMapInv (R := ℝ) (M := Fin q → ℝ)).toLinearMap := by
    refine (grassmannBasis q).ext fun s => ?_
    have hs : ((Finsupp.lapply ∅).comp (grassmannBasis q).repr.toLinearMap) (grassmannBasis q s) =
        if s = ∅ then (1 : ℝ) else 0 := by
      simp [Finsupp.single_apply]
    rw [hs]
    show _ = ExteriorAlgebra.algebraMapInv (grassmannBasis q s)
    rw [grassmannBasis, ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family,
      ExteriorAlgebra.ιMulti_apply, map_list_prod]
    split_ifs with h
    · subst h
      simp
    · refine (List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_ofFn.2
        ⟨⟨0, Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h)⟩, rfl⟩, ?_⟩)).symm
      simp [ExteriorAlgebra.algebraMapInv]
  exact LinearMap.congr_fun h x

/-- The body of a function at a point does not depend on the trivialisation. -/
theorem coefficient_empty_eq : ∀ (N : Supermanifold.{0}) (t t' : Trivialization N)
    (U : Opens N.space) (V V' : Opens (EuclideanSpace ℝ (Fin N.evenDim))) (hV : V ≤ t.image)
    (hV' : V' ≤ t'.image) (hU : chartPreimage t.chart V ≤ U) (hU' : chartPreimage t'.chart V' ≤ U)
    (a : N.functions U) (p : N.space) (hp : p ∈ t.domain) (hp' : p ∈ t'.domain),
    (t.chart ⟨p, hp⟩).1 ∈ V → (t'.chart ⟨p, hp'⟩).1 ∈ V' →
    t.coefficient hV hU ∅ a (t.chart ⟨p, hp⟩) =
      t'.coefficient hV' hU' ∅ a (t'.chart ⟨p, hp'⟩) := by
  intro N t t' U V V' hV hV' hU hU' a p hp hp' h h'
  have hpU : p ∈ U := hU (t.mem_chartPreimage h)
  rw [t.coefficient_eq hV hU ∅ a h, t'.coefficient_eq hV' hU' ∅ a h', repr_empty, repr_empty]
  by_contra hne
  let r := ExteriorAlgebra.algebraMapInv (t'.eval (t'.le_coords hV' hU' h') a)
  let b : N.functions U := a - algebraMap ℝ _ r
  let g := t.triv _ (t.coords_le U) (N.restrict (t.chartPreimage_coords_le U) b)
  have hz : ExteriorAlgebra.algebraMapInv (g.1 ⟨_, t.le_coords hV hU h⟩) ≠ 0 := by
    change ExteriorAlgebra.algebraMapInv (t.eval (t.le_coords hV hU h) b) ≠ 0
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply]
    exact sub_ne_zero.2 hne
  let O : Opens (EuclideanSpace ℝ (Fin N.evenDim)) :=
    ⟨Subtype.val '' {z | ExteriorAlgebra.algebraMapInv (g.1 z) ≠ 0},
      (t.coords U).2.isOpenMap_subtype_val _
        (isOpen_ne_fun (contMDiff_algebraMapInv g).continuous continuous_const)⟩
  have hO : O ≤ t.coords U := by rintro _ ⟨z, -, rfl⟩; exact z.2
  have hu : IsUnit (N.restrict (chartPreimage_mono t.chart hO)
      (N.restrict (t.chartPreimage_coords_le U) b)) := by
    let T := t.triv O (hO.trans (t.coords_le U))
    have h : IsUnit (T (N.restrict (chartPreimage_mono t.chart hO)
        (N.restrict (t.chartPreimage_coords_le U) b))) := by
      refine isUnit_of_body_ne_zero _ fun z => ?_
      rw [t.triv_restrict O _ hO (t.coords_le U)]
      obtain ⟨z', hz', e⟩ := z.2
      rw [show (⟨z.1, hO z.2⟩ : t.coords U) = z' from Subtype.ext e.symm]
      exact hz'
    simpa using h.map T.symm
  have hpO : p ∈ chartPreimage t.chart O := t.mem_chartPreimage (p := ⟨p, hp⟩) ⟨_, hz, rfl⟩
  refine ((hu.map (t'.eval (t'.mem_coords (p := ⟨p, hp'⟩) hpO))).map
    ExteriorAlgebra.algebraMapInv).ne_zero ?_
  rw [t'.eval_restrict _ _ (t'.mem_coords (p := ⟨p, hp'⟩) (t.mem_chartPreimage
    (p := ⟨p, hp⟩) (hO ⟨_, hz, rfl⟩))), t'.eval_restrict _ _ (t'.le_coords hV' hU' h'), map_sub,
    map_sub, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply]
  exact sub_self r

/-- The functions on the line, read in their coordinate but translated, are no trivialisation. -/
theorem not_exists_translated : ¬ ∃ (t : Trivialization line) (h : ⊤ ≤ t.image),
    (∀ x : t.domain, (t.chart x).1 = x.1.1) ∧ ∀ (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
      (z : EuclideanSpace ℝ (Fin 1)), t.coefficient h le_top ∅ (ofSmooth g hg) z = g (z 0 + 1) := by
  rintro ⟨t, h, hc, ht⟩
  let p := t.chart.symm ⟨0, h trivial⟩
  have h₁ := coefficient_empty_eq _ t lineTriv ⊤ ⊤ ⊤ h le_top le_top le_top
    (ofSmooth id contDiff_id) p.1 p.2 trivial trivial trivial
  have h₂ : (show EuclideanSpace ℝ (Fin 1) from (t.chart p).1) 0 + 1 = p.1.1 0 :=
    (ht id contDiff_id _).symm.trans (h₁.trans (coefficient_ofSmooth id contDiff_id _))
  rw [hc] at h₂
  exact (lt_add_one _).ne' h₂

/-- The topology sees derivatives: `sin ((n + 1)² x) / (n + 1)` is uniformly small but does not
tend to zero. -/
theorem small_not_tendsto : ∃ f : ℕ → line.functions ⊤,
    (∀ n z, |lineTriv.coefficient le_top le_top ∅ (V := ⊤) (f n) z| ≤ 1 / (n + 1 : ℝ)) ∧
      ¬ Tendsto f atTop (@nhds _ (functionsTopology line ⊤) 0) := by
  let g : ℕ → ℝ → ℝ := fun n x => Real.sin ((n + 1 : ℝ) ^ 2 * x) / (n + 1 : ℝ)
  have hg : ∀ n, ContDiff ℝ ∞ (g n) := fun n =>
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
  refine ⟨fun n => ofSmooth (g n) (hg n), fun n z => ?_, fun h => ?_⟩
  · refine (congrArg (|·|) (coefficient_ofSmooth _ _ z)).trans_le ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  · let i : DerivIndex line (⊤ : Opens line.space) :=
      ⟨lineTriv, ⊤, le_top, le_top, ∅, 1, {0}, isCompact_singleton, fun _ _ => trivial⟩
    have h0 := tendsto_functions_iff.1 h i
    rw [map_zero] at h0
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let ev : (i.compactSet →ᵇ JetSpace line i.order) → ℝ := fun F => F ⟨0, rfl⟩ fun _ => e
    have hev : Continuous ev := (continuous_eval_const (fun _ : Fin i.order => e)).comp
      (continuous_eval_const (F := i.compactSet →ᵇ JetSpace line i.order) ⟨0, rfl⟩)
    have h1 : Tendsto (fun n => ev (i.deriv (ofSmooth (g n) (hg n)))) atTop (𝓝 0) :=
      (hev.tendsto 0).comp h0
    have h2 : ∀ n : ℕ, ev (i.deriv (ofSmooth (g n) (hg n))) = (n + 1 : ℝ) := fun n => by
      let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
      have hd : HasFDerivAt (g n ∘ π) (((n + 1 : ℝ)) • π) 0 := by
        have hh : HasDerivAt (g n) ((n + 1 : ℝ)) (π 0) := by
          rw [map_zero]
          have := (((hasDerivAt_id (0 : ℝ)).const_mul ((n + 1 : ℝ) ^ 2)).sin).div_const
            (n + 1 : ℝ)
          simp only [id_eq, mul_zero, Real.cos_zero, one_mul, mul_one] at this
          rw [sq, mul_div_assoc, div_self (by positivity), mul_one] at this
          exact this.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [g, sq])
        exact hh.comp_hasFDerivAt _ π.hasFDerivAt
      have hc : lineTriv.coefficient le_top le_top ∅ (V := ⊤) (ofSmooth (g n) (hg n)) = g n ∘ π :=
        funext fun z => coefficient_ofSmooth _ _ z
      show iteratedFDeriv ℝ 1
        (lineTriv.coefficient le_top le_top ∅ (V := ⊤) (ofSmooth (g n) (hg n))) 0 (fun _ => e) = _
      rw [hc]
      refine (iteratedFDeriv_one_apply (f := g n ∘ π) (x := (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ => e)).trans ?_
      refine (DFunLike.congr_fun hd.fderiv e).trans ?_
      simp [π, e]
    simp only [h2] at h1
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) 0 h1

section Complexification

open FurtherNotions.ComplexFamilies

/-- The family `V` over the complexification of `S` is the family `W` over `S`, with the operator
`J` as the multiplication by `i`. -/
def IsComplexFamily (V : FurtherTheory.ModuleSheaf (complexification S)) (W : ModuleSheaf S)
    (J : W.Operator W) : Prop :=
  ∃ e : ∀ U : Opens S.space, V.sections U ≃+ W.sections U, (∀ U, IsHomeomorph (e U)) ∧
    (∀ U (a : S.functions U) x, e U (ofReal U a • x) = a • e U x) ∧
    (∀ U x, e U (Complex.I • x) = J.app U (e U x)) ∧
    (∀ U x, e U (V.parity U x) = W.parity U (e U x)) ∧
    ∀ {U U' : Opens S.space} (h : U ≤ U') x, e U (V.restrict h x) = W.restrict h (e U' x)

/-- The families over a supermanifold with complex functions, here the complexification of `S`, are
the families over `S` with a square root of `-1`. -/
theorem exists_isComplexFamily (V : FurtherTheory.ModuleSheaf (complexification S)) :
    ∃ (W : ModuleSheaf S) (J : W.Operator W), IsComplexFamily V W J :=
  ⟨realFamily V, imaginaryUnit V, fun U => AddEquiv.refl (V.sections U), fun _ => .id,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Exactly the square roots of `-1` make a family over `S` one over the complexification. -/
theorem exists_isComplexFamily_iff (W : ModuleSheaf S) (J : W.Operator W) :
    (∃ V, IsComplexFamily V W J) ↔ ∀ U x, J.app U (J.app U x) = -x := by
  constructor
  · rintro ⟨V, e, -, -, hi, -⟩ U x
    obtain ⟨x, rfl⟩ := (e U).surjective x
    rw [← hi, ← hi, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  · intro hJJ
    refine ⟨complexFamily J hJJ, fun U => AddEquiv.refl (W.sections U), fun _ => .id,
      fun U a (x : W.sections U) => ?_, fun U (x : W.sections U) => ?_, fun _ _ => rfl,
      fun _ _ => rfl⟩
    · change action J hJJ U ((1 : ℂ) ⊗ₜ[ℝ] a) x = a • x
      simp [action_apply]
    · change scalars J hJJ U Complex.I x = J.app U x
      simp [scalars_apply]

/-- The functions are a subspace of the complex functions. -/
theorem functionsTopology_eq_induced (U : Opens S.space) : functionsTopology S U =
    ((complexification S).functionsTopology U).induced (ofReal U) := by
  refine le_antisymm (continuous_iff_le_induced.1 continuous_one_tmul) ?_
  have h := induced_mono (g := ofReal U) (continuous_iff_le_induced.1 (continuous_re (U := U)))
  exact h.trans_eq (induced_compose.trans ((congrArg (fun f => (functionsTopology S U).induced f)
    (funext fun a => one_smul ℝ a)).trans (induced_id (t := _))))

variable {V V' W : ModuleSheaf S}

/-- The bilinear maps over the complexification, from complexifications of families, are the unique
extensions of the bilinear maps over `S`. -/
theorem existsUnique_complex_bilinear {Z : FurtherTheory.ModuleSheaf (complexification S)}
    (b : V.Bilinear V' (realFamily Z)) : ∃! b' : (complexified V).Bilinear (complexified V') Z,
      ∀ U x y, b'.app U (real V U x) (real V' U y) = b.app U x y := by
  obtain ⟨b', rfl⟩ := bijective_bilinearOnReal.2 b
  exact ⟨b', fun _ _ _ => rfl, fun c h => bijective_bilinearOnReal.1 (ModuleSheaf.Bilinear.ext
    (funext fun U => LinearMap.ext fun x => LinearMap.ext fun y => h U x y))⟩

/-- A bilinear map is a tensor product over the functions exactly if its complexification is one
over the complex functions. -/
theorem isTensor_iff_complex (m : V.Bilinear V' W) :
    ∃ m' : (complexified V).Bilinear (complexified V') (complexified W),
      (∀ U x y, m'.app U (real V U x) (real V' U y) = real W U (m.app U x y)) ∧
        (m'.IsTensor ↔ m.IsTensor) :=
  exists_isTensor_iff m

/-- A map over a morphism is a pullback exactly if its complexification is one. -/
theorem isPullback_iff_complex {T : Supermanifold.{u}} {f : Hom T S} {W : ModuleSheaf T}
    (φ : ModuleSheaf.Cohomomorphism f V W) : ∃ φ' : FurtherTheory.ModuleSheaf.BaseChange
      (complexMorphism f) (complexified V) (complexified W),
      (∀ U x, φ'.app U (real V U x) = real W _ (φ.app U x)) ∧ (φ'.IsPullback ↔ φ.IsPullback) :=
  exists_isPullback_iff φ

end Complexification

end Supermanifold.ModuleSheafSanity

end Tests

end
