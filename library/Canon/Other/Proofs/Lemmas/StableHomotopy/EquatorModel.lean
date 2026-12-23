import Canon.Other.Proofs.Lemmas.StableHomotopy.PlaneRotation
import Canon.Other.Proofs.StableHomotopy.SphereFamily
import Canon.Other.Proofs.StableHomotopy.ThomContraction
import Canon.Other.Proofs.StableHomotopy.BorelSpectrum

/-!
# The equator and its loops

The coordinate spectrum of a set `κ` has as its level `k + 1` the compactified `ℝ^κ ⊕ ℝ^k`. The
equator is the same spectrum over the free contractible base `S^∞`: the unit vectors `v` of
`ℝ^k`, the element of order two acting by `v ↦ -v` and by the reflection of `ℝ^k` normal to `v`.
Trading the part along `v` for a loop parameter gives an equivariant map of the equator to the
twist of the coordinate spectrum.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology
open scoped unitInterval

section collapse

variable {U A X : Type}

/-- A point of a space and a point of a compactification, in the compactified product. -/
def pairPoint (p : U × OnePoint A) : OnePoint (U × A) := OnePoint.map (Prod.mk p.1) p.2

@[simp]
theorem pairPoint_infty (u : U) : pairPoint (u, (∞ : OnePoint A)) = ∞ := rfl

@[simp]
theorem pairPoint_coe (u : U) (a : A) : pairPoint (u, (a : OnePoint A)) = ((u, a) : U × A) := rfl

variable [TopologicalSpace U] [TopologicalSpace A] [TopologicalSpace X]

omit [TopologicalSpace X] in
theorem continuous_pairPoint [T2Space U] [T2Space A] [LocallyCompactSpace A] :
    Continuous (pairPoint : U × OnePoint A → OnePoint (U × A)) := by
  have hj : IsOpenEmbedding (Prod.map id (↑) : U × A → U × OnePoint A) :=
    IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  have e : collapseMap (Prod.map id (↑) : U × A → U × OnePoint A) = pairPoint := funext fun p => by
    obtain ⟨u, y⟩ := p
    induction y using OnePoint.rec with
    | infty =>
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨⟨v, a⟩, h⟩
      exact coe_ne_infty a (congrArg Prod.snd h)
    | coe a => exact hj.injective.extend_apply _ _ (u, a)
  exact e ▸ continuous_collapseMap hj

/-- A function of a point and a point of a compactification, constant at infinity, on the
compactified product. -/
def collapseLift (g : U × OnePoint A → X) (x₀ : X) (p : OnePoint (U × A)) : X :=
  OnePoint.elim p x₀ fun q => g (q.1, (q.2 : OnePoint A))

omit [TopologicalSpace U] [TopologicalSpace A] [TopologicalSpace X] in
@[simp]
theorem collapseLift_coe (g : U × OnePoint A → X) (x₀ : X) (u : U) (a : A) :
    collapseLift g x₀ ((u, a) : U × A) = g (u, (a : OnePoint A)) := rfl

theorem continuous_collapseLift [CompactSpace U] {g : U × OnePoint A → X} (hg : Continuous g)
    {x₀ : X} (h : ∀ u, g (u, ∞) = x₀) : Continuous (collapseLift g x₀) := by
  have hj : IsEmbedding (Prod.map id (↑) : U × A → U × OnePoint A) :=
    IsEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe.isEmbedding
  refine continuous_def.2 fun s hs => (OnePoint.isOpen_def).2
    ⟨fun hinf => ?_, (hs.preimage hg).preimage hj.continuous⟩
  have e : Prod.map id (↑) '' (((↑) : U × A → OnePoint (U × A)) ⁻¹'
      (collapseLift g x₀ ⁻¹' s))ᶜ = g ⁻¹' sᶜ := by
    ext ⟨u, y⟩
    induction y using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun ⟨q, _, hq⟩ => coe_ne_infty q.2 (congrArg Prod.snd hq))
        fun hy => hy ?_
      exact (h u).symm ▸ hinf
    | coe a =>
      constructor
      · rintro ⟨q, hq, e⟩
        exact e ▸ hq
      · exact fun hq => ⟨(u, a), hq, rfl⟩
  exact hj.isCompact_iff.2 (e ▸ (hs.isClosed_compl.preimage hg).isCompact)

/-- With a parameter in a locally compact space as well. -/
theorem continuous_collapseLift_param [CompactSpace U] {R : Type} [TopologicalSpace R]
    [LocallyCompactSpace R] {g : R → U × OnePoint A → X}
    (hg : Continuous (Function.uncurry g)) {x₀ : X} (h : ∀ r u, g r (u, ∞) = x₀) :
    Continuous fun z : R × OnePoint (U × A) => collapseLift (g z.1) x₀ z.2 := by
  let G : U × OnePoint A → C(R, X) := fun p => ⟨fun r => g r p,
    hg.comp (continuous_id.prodMk continuous_const)⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _
    (hg.comp (continuous_snd.prodMk continuous_fst))
  have hL := continuous_collapseLift hG (x₀ := ContinuousMap.const R x₀) fun u =>
    ContinuousMap.ext fun r => h r u
  refine ((hL.comp continuous_snd).eval continuous_fst).congr ?_
  rintro ⟨r, y⟩
  induction y using OnePoint.rec with
  | infty => rfl
  | coe q => rfl

end collapse

variable {κ : Type} [Fintype κ] {k : ℕ}

omit [Fintype κ] in
theorem continuous_suspendVector [Finite κ] (k : ℕ) :
    Continuous (suspendVector k : I × OnePoint (Ambient κ k) → _) :=
  continuous_collapseMap (isOpenEmbedding_suspensionChart k)

/-- The levels of the coordinate spectrum. -/
def CoordinateSpace (κ : Type) : ℕ → TopCat.{0}
  | 0 => TopCat.of PUnit
  | k + 1 => TopCat.of (OnePoint (Ambient κ k))

/-- The base points of the coordinate spectrum. -/
def coordinateBase (κ : Type) : ∀ j, CoordinateSpace κ j
  | 0 => PUnit.unit
  | k + 1 => (∞ : OnePoint (Ambient κ k))

/-- The structure maps of the coordinate spectrum. -/
def coordinateStructure (κ : Type) [Fintype κ] :
    ∀ j, C(I × CoordinateSpace κ j, CoordinateSpace κ (j + 1))
  | 0 => ContinuousMap.const _ (coordinateBase κ 1)
  | k + 1 => ⟨suspendVector k, continuous_suspendVector k⟩

/-- The spectrum of the compactified coordinates: a sphere of degree one less than their
number. -/
def coordinateSpectrum (κ : Type) [Fintype κ] : Spectrum where
  space := CoordinateSpace κ
  base := coordinateBase κ
  structureMap := coordinateStructure κ
  structureMap_collapse j t := by
    rcases j with _ | k
    · intro _ _; rfl
    · exact suspendVector_collapse k t

/-- The unit vectors of `ℝ^k`. -/
abbrev UnitVector (k : ℕ) := {v : Fin k → ℝ // v ⬝ᵥ v = 1}

instance : IsEmpty (UnitVector 0) := ⟨fun v => by simpa [dotProduct] using v.2⟩

instance (k : ℕ) : CompactSpace (UnitVector k) :=
  isCompact_iff_compactSpace.1 ((isCompact_dotProduct_self_le (A := Fin k) 1).of_isClosed_subset
    (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const) fun _ h => le_of_eq h)

namespace UnitVector

/-- The unit vector with a new first coordinate zero. -/
def raise (v : UnitVector k) : UnitVector (k + 1) :=
  ⟨Fin.cons 0 v.1, by simpa [dotProduct, Fin.sum_univ_succ] using v.2⟩

theorem continuous_raise : Continuous (raise : UnitVector k → _) :=
  Continuous.subtype_mk (f := fun v : UnitVector k => (Fin.cons 0 v.1 : Fin (k + 1) → ℝ))
    (continuous_const.finCons continuous_subtype_val) _

/-- The opposite unit vector. -/
def negate (v : UnitVector k) : UnitVector k := ⟨-v.1, by simpa using v.2⟩

theorem continuous_negate : Continuous (negate : UnitVector k → _) :=
  continuous_subtype_val.neg.subtype_mk _

@[simp]
theorem negate_negate (v : UnitVector k) : v.negate.negate = v := Subtype.ext (neg_neg _)

end UnitVector

/-- A point of the equator other than the base point: a unit vector and a vector. -/
abbrev EquatorPoint (κ : Type) (k : ℕ) := UnitVector k × Ambient κ k

/-- The levels of the equator. -/
def EquatorSpace (κ : Type) : ℕ → TopCat.{0}
  | 0 => TopCat.of PUnit
  | k + 1 => TopCat.of (OnePoint (EquatorPoint κ k))

/-- The base points of the equator. -/
def equatorBase (κ : Type) : ∀ j, EquatorSpace κ j
  | 0 => PUnit.unit
  | k + 1 => (∞ : OnePoint (EquatorPoint κ k))

/-- The suspension of a point of the equator. -/
def suspendEquator (p : I × OnePoint (EquatorPoint κ k)) : OnePoint (EquatorPoint κ (k + 1)) :=
  collapseLift (fun q : UnitVector k × OnePoint (Ambient κ k) =>
    pairPoint (q.1.raise, suspendVector k (p.1, q.2))) ∞ p.2

theorem continuous_suspendEquator :
    Continuous (suspendEquator : I × OnePoint (EquatorPoint κ k) → _) := by
  refine continuous_collapseLift_param
    (g := fun (t : I) (q : UnitVector k × OnePoint (Ambient κ k)) =>
      pairPoint (q.1.raise, suspendVector k (t, q.2))) ?_ fun t u => ?_
  · exact continuous_pairPoint.comp ((UnitVector.continuous_raise.comp
      (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_collapseMap (isOpenEmbedding_suspensionChart k)).comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  · simp [suspendVector_collapse k t ∞ (.inr (.inr rfl))]

/-- The structure maps of the equator. -/
def equatorStructure (κ : Type) [Fintype κ] :
    ∀ j, C(I × EquatorSpace κ j, EquatorSpace κ (j + 1))
  | 0 => ContinuousMap.const _ (equatorBase κ 1)
  | _ + 1 => ⟨suspendEquator, continuous_suspendEquator⟩

omit [Fintype κ] in
theorem suspendEquator_collapse (t : I) (p : OnePoint (EquatorPoint κ k))
    (h : t = 0 ∨ t = 1 ∨ p = ∞) : suspendEquator (t, p) = ∞ := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe q =>
    obtain ⟨v, y⟩ := q
    simp [suspendEquator, suspendVector_collapse k t (y : OnePoint (Ambient κ k))
      (h.imp_right (Or.imp_right fun h => absurd h (coe_ne_infty (v, y))))]

/-- The underlying spectrum of the equator: the coordinate spectrum over the unit vectors. -/
def equatorUnderlying (κ : Type) [Fintype κ] : Spectrum where
  space := EquatorSpace κ
  base := equatorBase κ
  structureMap := equatorStructure κ
  structureMap_collapse j t := by
    rcases j with _ | k
    · intro _ _; rfl
    · exact suspendEquator_collapse t

/-- The reflection normal to a unit vector, in the auxiliary coordinates. -/
def equatorReflect (v : UnitVector k) (w : Ambient κ k) : Ambient κ k :=
  Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr - (2 * ((w ∘ Sum.inr) ⬝ᵥ v.1)) • v.1)

theorem equatorReflect_dotProduct (v : UnitVector k) (w : Ambient κ k) :
    equatorReflect v w ⬝ᵥ equatorReflect v w = w ⬝ᵥ w := by
  obtain ⟨z, y, rfl⟩ : ∃ z y, Sum.elim z y = w := ⟨_, _, Sum.elim_comp_inl_inr w⟩
  simp [equatorReflect, sumElim_dotProduct_sumElim, dotProduct_comm v.1 y, v.2]
  ring

omit [Fintype κ] in
theorem continuous_equatorReflect :
    Continuous fun p : UnitVector k × Ambient κ k => equatorReflect p.1 p.2 := by
  have hv : ∀ i : Fin k, Continuous fun p : UnitVector k × Ambient κ k => p.1.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hw : ∀ j, Continuous fun p : UnitVector k × Ambient κ k => p.2 j := fun j =>
    (continuous_apply j).comp continuous_snd
  refine continuous_pi fun a => ?_
  rcases a with a | a
  · exact hw (Sum.inl a)
  · exact (hw (Sum.inr a)).sub ((continuous_const.mul
      (continuous_finsetSum _ fun i _ => (hw (Sum.inr i)).mul (hv i))).mul (hv a))

omit [Fintype κ] in
theorem equatorReflect_negate (v : UnitVector k) (w : Ambient κ k) :
    equatorReflect v.negate (equatorReflect v w) = w := by
  obtain ⟨z, y, rfl⟩ : ∃ z y, Sum.elim z y = w := ⟨_, _, Sum.elim_comp_inl_inr w⟩
  funext a
  rcases a with a | a
  · rfl
  · simp [equatorReflect, UnitVector.negate, v.2]
    ring

omit [Fintype κ] in
theorem equatorReflect_raiseVector (v : UnitVector k) (b : ℝ) (w : Ambient κ k) :
    equatorReflect v.raise ((splitFirst k).symm (b, w)) =
      (splitFirst k).symm (b, equatorReflect v w) := by
  funext a
  rcases a with a | a
  · rfl
  · induction a using Fin.cases <;>
      simp [equatorReflect, splitFirst, UnitVector.raise, dotProduct, Fin.sum_univ_succ]

/-- The involution of the equator in one level. -/
def equatorFlip : OnePoint (EquatorPoint κ k) → OnePoint (EquatorPoint κ k) :=
  collapseLift (fun q => pairPoint (q.1.negate, OnePoint.map (equatorReflect q.1) q.2)) ∞

theorem continuous_equatorFlip :
    Continuous (equatorFlip : OnePoint (EquatorPoint κ k) → _) :=
  continuous_collapseLift (continuous_pairPoint.comp
    ((UnitVector.continuous_negate.comp continuous_fst).prodMk
      (continuous_onePointMap_of_dotProduct continuous_equatorReflect equatorReflect_dotProduct)))
    fun _ => rfl

omit [Fintype κ] in
theorem equatorFlip_equatorFlip (p : OnePoint (EquatorPoint κ k)) :
    equatorFlip (equatorFlip p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe q =>
    obtain ⟨v, y⟩ := q
    simp [equatorFlip, equatorReflect_negate]

omit [Fintype κ] in
theorem equatorFlip_suspendEquator (t : I) (p : OnePoint (EquatorPoint κ k)) :
    equatorFlip (suspendEquator (t, p)) = suspendEquator (t, equatorFlip p) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [suspendEquator_collapse t ∞ (.inr (.inr rfl))]
    exact (suspendEquator_collapse t ∞ (.inr (.inr rfl))).symm
  | coe q =>
    obtain ⟨v, y⟩ := q
    have hv : v.negate.raise = v.raise.negate :=
      Subtype.ext (funext fun a => by induction a using Fin.cases <;> simp [UnitVector.negate,
        UnitVector.raise])
    rcases intervalChart_cases t with rfl | rfl | ⟨b, rfl⟩
    · rw [suspendEquator_collapse _ _ (.inl rfl), suspendEquator_collapse _ _ (.inl rfl)]
      rfl
    · rw [suspendEquator_collapse _ _ (.inr (.inl rfl)),
        suspendEquator_collapse _ _ (.inr (.inl rfl))]
      rfl
    · simp [equatorFlip, suspendEquator, suspendVector_chart, equatorReflect_raiseVector, hv]

/-- The involution in each level. -/
def equatorFlipLevel (κ : Type) [Fintype κ] : ∀ j, C(EquatorSpace κ j, EquatorSpace κ j)
  | 0 => ContinuousMap.id _
  | _ + 1 => ⟨equatorFlip, continuous_equatorFlip⟩

/-- The involution of the equator. -/
def equatorInvolution (κ : Type) [Fintype κ] : equatorUnderlying κ ⟶ equatorUnderlying κ where
  app := equatorFlipLevel κ
  map_base j := by rcases j with _ | k <;> rfl
  comm j t := by
    rcases j with _ | k
    · intro _; rfl
    · exact equatorFlip_suspendEquator t

theorem equatorInvolution_comp_self (κ : Type) [Fintype κ] :
    equatorInvolution κ ≫ equatorInvolution κ = 𝟙 _ :=
  Spectrum.Hom.ext (funext fun j => ContinuousMap.ext (by
    rcases j with _ | k
    · intro _; rfl
    · exact equatorFlip_equatorFlip))

/-- The identity for `0` and the involution for `1`. -/
def equatorAction (κ : Type) [Fintype κ] (g : TwoGroup) :
    equatorUnderlying κ ⟶ equatorUnderlying κ :=
  if g.toAdd = 0 then 𝟙 _ else equatorInvolution κ

/-- The equator as a Borel spectrum, the element of order two acting freely on the base. -/
def equatorSpectrum (κ : Type) [Fintype κ] : BorelSpectrum TwoGroup where
  V := equatorUnderlying κ
  ρ :=
    { toFun := equatorAction κ
      map_one' := if_pos rfl
      map_mul' := fun g h => by
        have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        rcases hz g.toAdd with hg | hg <;> rcases hz h.toAdd with hh | hh <;>
          simp [equatorAction, hg, hh, h2, toAdd_mul, End.mul_def, equatorInvolution_comp_self] }

/-- The component along `v` becomes the last coordinate, the new first one takes its place. -/
def equatorShear (v : UnitVector k) (w : Ambient κ (k + 1)) : Ambient κ (1 + k) :=
  Sum.elim (w ∘ Sum.inl) fun i =>
    (Fin.snoc (Fin.tail (w ∘ Sum.inr) +
        (w (Sum.inr 0) - Fin.tail (w ∘ Sum.inr) ⬝ᵥ v.1) • v.1)
      (Fin.tail (w ∘ Sum.inr) ⬝ᵥ v.1) : Fin (k + 1) → ℝ) (Fin.cast (Nat.add_comm 1 k) i)

omit [Fintype κ] in
theorem continuous_equatorShear :
    Continuous fun p : UnitVector k × Ambient κ (k + 1) => equatorShear p.1 p.2 := by
  have hv : ∀ i : Fin k, Continuous fun p : UnitVector k × Ambient κ (k + 1) => p.1.1 i :=
    fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hw : ∀ j, Continuous fun p : UnitVector k × Ambient κ (k + 1) => p.2 j := fun j =>
    (continuous_apply j).comp continuous_snd
  have hc : Continuous fun p : UnitVector k × Ambient κ (k + 1) =>
      Fin.tail (p.2 ∘ Sum.inr) ⬝ᵥ p.1.1 :=
    continuous_finsetSum _ fun i _ => (hw (Sum.inr i.succ)).mul (hv i)
  refine continuous_pi fun a => ?_
  rcases a with a | a
  · exact hw (Sum.inl a)
  · have e : ∀ j : Fin (k + 1), Continuous fun p : UnitVector k × Ambient κ (k + 1) =>
        (Fin.snoc (Fin.tail (p.2 ∘ Sum.inr) +
          (p.2 (Sum.inr 0) - Fin.tail (p.2 ∘ Sum.inr) ⬝ᵥ p.1.1) • p.1.1)
          (Fin.tail (p.2 ∘ Sum.inr) ⬝ᵥ p.1.1) : Fin (k + 1) → ℝ) j := fun j => by
      induction j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hc
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact (hw (Sum.inr j.succ)).add (((hw (Sum.inr 0)).sub hc).mul (hv j))
    exact e (Fin.cast (Nat.add_comm 1 k) a)

theorem equatorShear_dotProduct (v : UnitVector k) (w : Ambient κ (k + 1)) :
    equatorShear v w ⬝ᵥ equatorShear v w = w ⬝ᵥ w := by
  have e : ∀ f : Fin (k + 1) → ℝ,
      ∑ i : Fin (1 + k), f (Fin.cast (Nat.add_comm 1 k) i) * f (Fin.cast (Nat.add_comm 1 k) i) =
        ∑ i, f i * f i := fun f =>
    (finCongr (Nat.add_comm 1 k)).sum_comp fun i => f i * f i
  obtain ⟨z, c, rfl⟩ : ∃ z c, Sum.elim z c = w := ⟨_, _, Sum.elim_comp_inl_inr w⟩
  obtain ⟨a, y, rfl⟩ : ∃ a y, Fin.cons a y = c := ⟨_, _, Fin.cons_self_tail c⟩
  simp only [equatorShear, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Sum.elim_inr, Fin.tail_cons, Fin.cons_zero]
  congr 1
  refine (e _).trans ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  show (y + (a - y ⬝ᵥ v.1) • v.1) ⬝ᵥ (y + (a - y ⬝ᵥ v.1) • v.1) + _ = _
  rw [show (Fin.cons a y : Fin (k + 1) → ℝ) ⬝ᵥ Fin.cons a y = a * a + y ⬝ᵥ y by
    simp [dotProduct, Fin.sum_univ_succ]]
  simp [dotProduct_comm v.1 y, v.2]
  ring

/-- The loop over a point of the equator at a time. -/
def equatorLoopPoint (p : (UnitVector k × OnePoint (Ambient κ k)) × I) :
    OnePoint (Ambient κ (1 + k)) :=
  OnePoint.map (equatorShear p.1.1) (suspendVector k (p.2, p.1.2))

theorem continuous_equatorLoopPoint :
    Continuous (equatorLoopPoint :
      (UnitVector k × OnePoint (Ambient κ k)) × I → OnePoint (Ambient κ (1 + k))) := by
  have h1 := continuous_onePointMap_of_dotProduct
    (F := fun (v : UnitVector k) (w : Ambient κ (k + 1)) => equatorShear v w)
    continuous_equatorShear equatorShear_dotProduct
  have h2 : Continuous fun p : (UnitVector k × OnePoint (Ambient κ k)) × I =>
      (p.1.1, suspendVector k (p.2, p.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk ((continuous_suspendVector k).comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  refine Continuous.congr (h1.comp h2) fun p => ?_
  simp only [Function.comp_apply, equatorLoopPoint]

omit [Fintype κ] in
theorem equatorLoopPoint_collapse (v : UnitVector k) (y : OnePoint (Ambient κ k)) (t : I)
    (h : t = 0 ∨ t = 1 ∨ y = ∞) : equatorLoopPoint ((v, y), t) = ∞ := by
  rw [equatorLoopPoint, suspendVector_collapse k t y h]
  rfl

/-- The loop over a point of the equator. -/
def equatorPath (q : UnitVector k × OnePoint (Ambient κ k)) :
    Path (∞ : OnePoint (Ambient κ (1 + k))) ∞ where
  toFun t := equatorLoopPoint (q, t)
  continuous_toFun := continuous_equatorLoopPoint.comp (continuous_const.prodMk continuous_id)
  source' := equatorLoopPoint_collapse _ _ _ (.inl rfl)
  target' := equatorLoopPoint_collapse _ _ _ (.inr (.inl rfl))

theorem equatorPath_infty (v : UnitVector k) :
    equatorPath (v, (∞ : OnePoint (Ambient κ k))) = Path.refl _ :=
  Path.ext (funext fun t => equatorLoopPoint_collapse v ∞ t (.inr (.inr rfl)))

theorem continuous_equatorPath :
    Continuous (equatorPath : UnitVector k × OnePoint (Ambient κ k) → _) :=
  Path.continuous_uncurry_iff.1 continuous_equatorLoopPoint

/-- The loops of the equator in each level. -/
def equatorLoopLevel (κ : Type) [Fintype κ] :
    ∀ j, C(EquatorSpace κ j, (gammaTwistFunctor.obj (coordinateSpectrum κ)).V.space j)
  | 0 => ContinuousMap.const _ ((gammaTwistFunctor.obj (coordinateSpectrum κ)).V.base 0)
  | _ + 1 => ⟨collapseLift equatorPath (Path.refl _),
      continuous_collapseLift continuous_equatorPath equatorPath_infty⟩

omit [Fintype κ] in
theorem equatorShear_raise (v : UnitVector k) (a b : ℝ) (w : Ambient κ k) :
    equatorShear v.raise ((splitFirst (k + 1)).symm (a, (splitFirst k).symm (b, w))) =
      (splitFirst (1 + k)).symm (b, equatorShear v ((splitFirst k).symm (a, w))) := by
  funext i
  rcases i with i | i
  · rfl
  · simp only [equatorShear, splitFirst, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Fin.tail_cons, Fin.cons_zero,
      UnitVector.raise]
    have hd : (Fin.cons b (w ∘ Sum.inr) : Fin (k + 1) → ℝ) ⬝ᵥ Fin.cons 0 v.1 =
        (w ∘ Sum.inr) ⬝ᵥ v.1 := by simp [dotProduct, Fin.sum_univ_succ]
    rw [hd]
    induction i using Fin.cases with
    | zero =>
      rw [show Fin.cast (Nat.add_comm 1 (k + 1)) (0 : Fin (1 + k + 1)) = (0 : Fin (k + 1)).castSucc
        from rfl, Fin.snoc_castSucc]
      simp
    | succ i =>
      rw [show Fin.cast (Nat.add_comm 1 (k + 1)) i.succ = (Fin.cast (Nat.add_comm 1 k) i).succ
        from rfl, Fin.cons_succ]
      simp only [Function.comp_def]
      generalize Fin.cast (Nat.add_comm 1 k) i = j
      induction j using Fin.lastCases with
      | last => rw [Fin.succ_last]; simp
      | cast j => simp [- Fin.castSucc_succ, Fin.succ_castSucc]

omit [Fintype κ] in
theorem equatorShear_flip (v : UnitVector k) (a : ℝ) (w : Ambient κ k) :
    equatorShear v.negate ((splitFirst k).symm (a, equatorReflect v w)) =
      equatorShear v ((splitFirst k).symm (-a, w)) := by
  funext i
  rcases i with i | i
  · rfl
  · simp only [equatorShear, equatorReflect, splitFirst, Homeomorph.homeomorph_mk_coe_symm,
      Equiv.coe_fn_symm_mk, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Fin.tail_cons,
      Fin.cons_zero, UnitVector.negate]
    generalize Fin.cast (Nat.add_comm 1 k) i = j
    induction j using Fin.lastCases <;> simp [v.2] <;> ring

theorem equatorPath_flip (q : EquatorPoint κ k) :
    collapseLift equatorPath (Path.refl _) (equatorFlip (q : OnePoint (EquatorPoint κ k))) =
      (equatorPath (q.1, (q.2 : OnePoint (Ambient κ k)))).symm := by
  obtain ⟨v, y⟩ := q
  refine Path.ext (funext fun t => ?_)
  show equatorLoopPoint ((v.negate, (equatorReflect v y : OnePoint (Ambient κ k))), t) =
    equatorLoopPoint ((v, (y : OnePoint (Ambient κ k))), σ t)
  rcases intervalChart_cases t with rfl | rfl | ⟨a, rfl⟩
  · rw [unitInterval.symm_zero, equatorLoopPoint_collapse _ _ _ (.inl rfl),
      equatorLoopPoint_collapse _ _ _ (.inr (.inl rfl))]
  · rw [unitInterval.symm_one, equatorLoopPoint_collapse _ _ _ (.inr (.inl rfl)),
      equatorLoopPoint_collapse _ _ _ (.inl rfl)]
  · rw [← intervalChart_neg]
    simp [equatorLoopPoint, suspendVector_chart, equatorShear_flip]

theorem equatorPath_suspend (t : I) (q : EquatorPoint κ k) (r : I) :
    collapseLift equatorPath (Path.refl _)
      (suspendEquator (t, (q : OnePoint (EquatorPoint κ k)))) r =
      suspendVector (1 + k) (t, equatorLoopPoint ((q.1, (q.2 : OnePoint (Ambient κ k))), r)) := by
  obtain ⟨v, y⟩ := q
  rcases intervalChart_cases t with rfl | rfl | ⟨b, rfl⟩
  · rw [suspendEquator_collapse _ _ (.inl rfl), suspendVector_collapse _ 0 _ (.inl rfl)]
    rfl
  · rw [suspendEquator_collapse _ _ (.inr (.inl rfl)),
      suspendVector_collapse _ 1 _ (.inr (.inl rfl))]
    rfl
  simp only [suspendEquator, collapseLift_coe, suspendVector_chart, pairPoint_coe]
  show equatorLoopPoint ((v.raise, _), r) = _
  rcases intervalChart_cases r with rfl | rfl | ⟨a, rfl⟩
  · rw [equatorLoopPoint_collapse _ _ _ (.inl rfl), equatorLoopPoint_collapse _ _ _ (.inl rfl),
      suspendVector_collapse _ _ _ (.inr (.inr rfl))]
  · rw [equatorLoopPoint_collapse _ _ _ (.inr (.inl rfl)),
      equatorLoopPoint_collapse _ _ _ (.inr (.inl rfl)),
      suspendVector_collapse _ _ _ (.inr (.inr rfl))]
  · simp [equatorLoopPoint, suspendVector_chart, equatorShear_raise]

/-- The loops of the equator, a map to the twist of the coordinate spectrum. -/
def equatorLoopHom (κ : Type) [Fintype κ] :
    (equatorSpectrum κ).V ⟶ (gammaTwistFunctor.obj (coordinateSpectrum κ)).V where
  app := equatorLoopLevel κ
  map_base j := by rcases j with _ | k <;> rfl
  comm j t := by
    rcases j with _ | k
    · intro _
      exact ((gammaTwistFunctor.obj (coordinateSpectrum κ)).V.structureMap_collapse 0 t _
        (.inr (.inr rfl))).symm
    · intro p
      refine Path.ext (funext fun r => ?_)
      induction (p : OnePoint (EquatorPoint κ k)) using OnePoint.rec with
      | infty => exact (suspendVector_collapse (1 + k) t ∞ (.inr (.inr rfl))).symm
      | coe q => exact equatorPath_suspend t q r

theorem equatorInvolution_comp_equatorLoopHom (κ : Type) [Fintype κ] :
    equatorInvolution κ ≫ equatorLoopHom κ =
      equatorLoopHom κ ≫ ((coordinateSpectrum κ).shift 1).reverse := by
  refine Spectrum.Hom.ext (funext fun j => ContinuousMap.ext ?_)
  rcases j with _ | k
  · intro _; exact Path.refl_symm.symm
  · intro p
    induction (p : OnePoint (EquatorPoint κ k)) using OnePoint.rec with
    | infty => exact Path.refl_symm.symm
    | coe q => exact equatorPath_flip q

/-- The loops of the equator, equivariantly. -/
def equatorLoop (κ : Type) [Fintype κ] :
    equatorSpectrum κ ⟶ gammaTwistFunctor.obj (coordinateSpectrum κ) where
  hom := equatorLoopHom κ
  comm g := by
    change equatorAction κ g ≫ equatorLoopHom κ =
      equatorLoopHom κ ≫ (gammaTwist (trivialBorel TwoGroup (coordinateSpectrum κ))).ρ g
    rw [gammaTwist_trivialBorel_ρ, equatorAction, reflectLoop]
    split_ifs
    · exact (Category.id_comp (equatorLoopHom κ)).trans (Category.comp_id (equatorLoopHom κ)).symm
    · exact equatorInvolution_comp_equatorLoopHom κ

end StableHomotopy

end Canon

end
