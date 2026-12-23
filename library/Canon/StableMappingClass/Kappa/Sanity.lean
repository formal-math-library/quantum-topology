/-
Tests for the Miller–Morita–Mumford classes.
-/
import Canon.GroupCohomology.TrivialCup.Sanity
import Canon.Lemmas.StableMappingClass.FibreIntegral.Existence
import Canon.Lemmas.StableMappingClass.FibreIntegral.FundamentalClass
import Canon.Lemmas.StableMappingClass.GroupHomology.ProjectionFormula
import Canon.Lemmas.StableMappingClass.Kappa.ClosedPullback
import Canon.Lemmas.StableMappingClass.Kappa.EulerCharacterisation
import Canon.Lemmas.StableMappingClass.Kappa.Integral
import Canon.Lemmas.StableMappingClass.Kappa.Uniqueness
import Canon.StableMappingClass.Kappa
import Canon.StableMappingClass.SurfaceBundle.Sanity

/-!
# Tests for the Miller–Morita–Mumford classes

* Powers are products over consecutive pairs, natural and homogeneous.
* On the product of the torus with a surface of genus two and more, for the two-classes `a ± b`,
  `a` of the fibre and `b` of the base, the integrals of the squares differ by `4 (2 - 2g) b`, so
  one of them is not zero.
* The Euler number of the fibre is `-2` in genus two, `-4` in genus three, none in genus at most
  one.
* Every surface of genus at least two with one boundary circle has exactly one class in each
  degree, whatever the capped surface, the gluing, the marked point and the capping.
* The classes are Morita's, pulled back from the closed surface by capping and forgetting the
  point: there they are the integrals, along the fibre of `Mod(S', x) → Mod(S')`, of the powers of
  the only class that capping kills and that is `2 - 2g` on this fibre.
* The class of a capping is the integral for a transfer from the fundamental cycle of the fibre
  marked positively by the boundary, with coefficient one.
* The transfer of a class is integration along the fibre in every degree: it sends `p^* b ∪ ev` to
  `(2 - 2g) b` on the universal bundle, so the base classes come back with the Euler number.
* `κ₀` is the constant `2 - 2g`: it does not depend on the choices and is not zero.
* In genus at most one, and for surfaces without boundary, for example the empty one, there are
  no classes.
-/

namespace StableMappingClass.KappaSanity

open CategoryTheory groupCohomology groupCohomology.TrivialCupSanity
open scoped Manifold ContDiff

noncomputable section

/-- The first two powers. -/
theorem cupPow_values {G : Type} [Group G] (a : groupCohomology (Rep.trivial ℚ G ℚ) 2) :
    cupPow a 0 = a ∧ cupPow a 1 = trivialCup 2 2 a a :=
  ⟨rfl, rfl⟩

section Powers

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- The cochain whose value is the product of the values of `f` on the consecutive pairs. -/
def powCochain (f : (Fin 2 → G) → k) (m : ℕ) (x : Fin (2 * m + 2) → G) : k :=
  ∏ j : Fin (m + 1), f ![x ⟨2 * (j : ℕ), by omega⟩, x ⟨2 * (j : ℕ) + 1, by omega⟩]

/-- A power of the class of a cocycle is the class of the product over consecutive pairs. -/
theorem cupPow_π (z : cocycles (Rep.trivial k G k) 2) (m : ℕ) :
    ∃ w : cocycles (Rep.trivial k G k) (2 * m + 2),
      π _ (2 * m + 2) w = cupPow (π _ 2 z) m ∧
        ∀ x, iCocycles _ (2 * m + 2) w x = powCochain (iCocycles _ 2 z) m x := by
  induction m with
  | zero =>
    refine ⟨z, rfl, fun x => ?_⟩
    simp only [powCochain, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    show iCocycles (Rep.trivial k G k) 2 z x = iCocycles (Rep.trivial k G k) 2 z _
    refine congrArg (iCocycles (Rep.trivial k G k) 2 z) (funext fun i => ?_)
    fin_cases i <;> rfl
  | succ m ih =>
    obtain ⟨w, hw, hv⟩ := ih
    refine ⟨cocycleMul w z, ?_, fun x => ?_⟩
    · show _ = trivialCup (2 * m + 2) 2 (cupPow (π _ 2 z) m) (π _ 2 z)
      rw [← hw, TrivialCupSanity.trivialCup_π w z (cocycleMul w z)
        (TrivialCupSanity.cocycleMul_apply w z)]
      rfl
    · rw [TrivialCupSanity.cocycleMul_apply]
      erw [hv]
      simp only [powCochain]
      rw [Fin.prod_univ_castSucc (n := m + 1)]
      congr 1
      refine congrArg (iCocycles (Rep.trivial k G k) 2 z) (funext fun i => ?_)
      fin_cases i <;> exact congrArg x (Fin.ext (by simp))

/-- Powers commute with pulling back. -/
theorem map_cupPow {H : Type u} [Group H] (f : G →* H)
    (a : groupCohomology (Rep.trivial k H k) 2) (m : ℕ) :
    groupCohomology.map f (TrivialCupSanity.resTrivial f) (2 * m + 2) (cupPow a m) =
      cupPow (groupCohomology.map f (TrivialCupSanity.resTrivial f) 2 a) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show groupCohomology.map f _ (2 * m + 2 + 2) (trivialCup (2 * m + 2) 2 (cupPow a m) a) =
      trivialCup (2 * m + 2) 2 _ _
    rw [TrivialCupSanity.map_trivialCup, ih]

/-- Powers are homogeneous. -/
theorem cupPow_smul (c : k) (a : groupCohomology (Rep.trivial k G k) 2) (m : ℕ) :
    cupPow (c • a) m = c ^ (m + 1) • cupPow a m := by
  induction m with
  | zero =>
    show c • a = c ^ (0 + 1) • a
    rw [zero_add, pow_one]
  | succ m ih =>
    show trivialCup (2 * m + 2) 2 (cupPow (c • a) m) (c • a) = _
    rw [ih]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [pow_succ' c (m + 1)]
    rfl

end Powers

/-- The fibre of genus two has Euler number `-2`. -/
theorem isFibreEulerNumber_two : IsFibreEulerNumber 2 (-2) := ⟨le_rfl, by norm_num⟩

/-- The fibre of genus three has Euler number `-4`, and no other. -/
theorem isFibreEulerNumber_three : ∀ r : ℚ, IsFibreEulerNumber 3 r ↔ r = -4 :=
  fun _ => ⟨fun h => h.2.trans (by norm_num), fun h => ⟨by norm_num, h.trans (by norm_num)⟩⟩

/-- The sphere and the torus are left out. -/
theorem not_isFibreEulerNumber_of_le_one : ∀ (g : ℕ) (r : ℚ), g ≤ 1 → ¬ IsFibreEulerNumber g r :=
  fun _ _ hg h => by have := h.1; omega

/-- From genus two on the Euler characteristic is not zero. -/
theorem two_sub_ne_zero {g : ℕ} (hg : 2 ≤ g) : (2 - 2 * (g : ℚ)) ≠ 0 := by
  have : (2 : ℚ) ≤ g := by exact_mod_cast hg
  linarith

/-- A transfer of a bundle with surface fibre that starts where a class is not zero starts at a
fundamental class, so its values are integrals along the fibre. -/
theorem isFibreIntegral_of_value {G B : Type} [Group G] [Group B] {p : B →* G}
    (hp : Function.Surjective p) {g : ℕ} (hg : 1 ≤ g) (f : Surface.surfaceGroup g ≃* p.ker)
    {ev : groupCohomology (Rep.trivial ℚ B ℚ) 2} {r : ℚ} (hr : r ≠ 0)
    {T : ∀ n : ℕ, (Fin n → G) → FibreChain ℚ G B (n + 2)} (hv : IsFibreValue p ev (T 0 ![]) r)
    {n : ℕ} {a : groupCohomology (Rep.trivial ℚ B ℚ) (n + 2)}
    {b : groupCohomology (Rep.trivial ℚ G ℚ) n} (h : IsTransferIntegral p T a b) :
    IsFibreIntegral p T a b := by
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup ℚ hg f
  exact ⟨fun _ hz => exists_fibreBoundary_eq_sub_smul hp e₂ hr hv hz,
    fun _ _ hd => eq_zero_of_fibreBoundary_eq_smul hr hv hd, h⟩

section Torus

/-- The fundamental group of the torus. -/
abbrev Torus : Type := Multiplicative (ℤ × ℤ)

/-- The area form of the torus on two elements. -/
def area (x : Fin 2 → Torus) : ℚ := ((x 0).toAdd.1 : ℚ) * ((x 1).toAdd.2 : ℚ)

theorem d_area : inhomogeneousCochains.d (Rep.trivial ℚ Torus ℚ) 2 area = 0 := by
  funext x
  refine (TrivialCup.d_trivial_apply _ x).trans ?_
  simp [Fin.sum_univ_four, area, TrivialCup.face_apply]
  show _ = (0 : ℚ)
  ring

/-- The cocycle of the area. -/
def areaCocycle : cocycles (Rep.trivial ℚ Torus ℚ) 2 := cocyclesMk area d_area

/-- The class of the area. -/
def areaClass : groupCohomology (Rep.trivial ℚ Torus ℚ) 2 := π _ 2 areaCocycle

theorem areaCocycle_apply (x : Fin 2 → Torus) :
    iCocycles (Rep.trivial ℚ Torus ℚ) 2 areaCocycle x = area x :=
  congrFun (iCocycles_mk _ d_area) x

/-- The square of a torus in the fibre over the identity. -/
def square {G B : Type} [Group G] [Group B] (ι : Torus →* B) : FibreChain ℚ G B 2 :=
  Finsupp.single (1, ![ι (Multiplicative.ofAdd (1, 0)), ι (Multiplicative.ofAdd (0, 1))]) 1 -
    Finsupp.single (1, ![ι (Multiplicative.ofAdd (0, 1)), ι (Multiplicative.ofAdd (1, 0))]) 1

/-- A torus in the kernel is a cycle of the fibre. -/
theorem square_cycle {G B : Type} [Group G] [Group B] {p : B →* G} {ι : Torus →* B}
    (hι : ∀ v, p (ι v) = 1) : fibreBoundary p 1 (square (G := G) ι) = 0 := by
  have e : ∀ a b : B, p a = 1 →
      fibreBoundary p 1 (Finsupp.single (1, ![a, b]) (1 : ℚ)) =
        Finsupp.single (1, ![b]) 1 - Finsupp.single (1, ![a * b]) 1 +
          Finsupp.single (1, ![a]) 1 := by
    intro a b ha
    rw [fibreBoundary_single, Fin.sum_univ_two]
    have h1 : (fun i : Fin 1 => ![a, b] i.succ) = ![b] := by funext i; fin_cases i; rfl
    have h2 : Fin.contractNth 0 (· * ·) ![a, b] = ![a * b] := by funext i; fin_cases i; rfl
    have h3 : Fin.contractNth 1 (· * ·) ![a, b] = ![a] := by funext i; fin_cases i; rfl
    rw [h1, h2, h3]
    simp [ha]
    abel
  rw [square, map_sub, e _ _ (hι _), e _ _ (hι _), ← map_mul ι, ← map_mul ι,
    mul_comm (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))]
  abel

/-- The fundamental group of the surface of genus `n + 1`. -/
abbrev Fibre (n : ℕ) : Type := Surface.surfaceGroup (n + 1)

/-- The coordinates on the torus of the first handle. -/
def firstHandle (n : ℕ) : Fibre n →* Torus :=
  Surface.surfaceGroup.ofHandles (fun i => if i = 0 then Multiplicative.ofAdd (1, 0) else 1)
    (fun i => if i = 0 then Multiplicative.ofAdd (0, 1) else 1)
    (List.prod_eq_one fun w hw => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
      dsimp only
      rw [mul_comm (if i = 0 then Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) else 1)]
      group)

/-- The commutator of a handle. -/
def handle {n : ℕ} (i : Fin (n + 1)) : Fibre n :=
  Surface.surfaceGroup.genA i * Surface.surfaceGroup.genB i * (Surface.surfaceGroup.genA i)⁻¹ *
    (Surface.surfaceGroup.genB i)⁻¹

/-- The fundamental cycle of the surface in the fibre: a square for each handle and the products
of the handles before. -/
def surfaceCycle {G B : Type} [Group G] [Group B] {n : ℕ} (ι : Fibre n →* B) :
    FibreChain ℚ G B 2 :=
  let s (u v : Fibre n) : FibreChain ℚ G B 2 := Finsupp.single (1, ![ι u, ι v]) 1
  ∑ i, (s (Surface.surfaceGroup.genA i) (Surface.surfaceGroup.genB i) -
    s (Surface.surfaceGroup.genB i) (Surface.surfaceGroup.genA i) -
    s (handle i) (Surface.surfaceGroup.genB i * Surface.surfaceGroup.genA i) +
    s (Fin.partialProd handle i.castSucc) (handle i))

/-- The fundamental cycle is a cycle. -/
theorem surfaceCycle_cycle {G B : Type} [Group G] [Group B] {p : B →* G} {n : ℕ}
    {ι : Fibre n →* B} (hι : ∀ v, p (ι v) = 1) :
    fibreBoundary p 1 (surfaceCycle (G := G) ι) = 0 := by
  have e : ∀ u v : Fibre n,
      fibreBoundary p 1 (Finsupp.single (1, ![ι u, ι v]) (1 : ℚ)) =
        Finsupp.single (1, ![ι v]) 1 - Finsupp.single (1, ![ι (u * v)]) 1 +
          Finsupp.single (1, ![ι u]) 1 := by
    intro u v
    rw [fibreBoundary_single, Fin.sum_univ_two]
    have h1 : (fun i : Fin 1 => ![ι u, ι v] i.succ) = ![ι v] := by funext i; fin_cases i; rfl
    have h2 : Fin.contractNth 0 (· * ·) ![ι u, ι v] = ![ι (u * v)] := by
      funext i; fin_cases i; exact (map_mul ι u v).symm
    have h3 : Fin.contractNth 1 (· * ·) ![ι u, ι v] = ![ι u] := by funext i; fin_cases i; rfl
    rw [h1, h2, h3]
    simp [hι]
    abel
  let f (j : Fin (n + 2)) : FibreChain ℚ G B 1 :=
    Finsupp.single (1, ![ι (Fin.partialProd handle j)]) 1
  simp only [surfaceCycle, map_sum]
  rw [Finset.sum_congr rfl (g := fun i => f i.castSucc - f i.succ) fun i _ => ?_,
    Finset.sum_sub_distrib]
  · have h1 := Fin.sum_univ_castSucc f
    have h2 := Fin.sum_univ_succ f
    have h0 : f 0 = f (Fin.last (n + 1)) := by
      simp only [f, Fin.partialProd_zero]
      congr 4
      rw [Fin.partialProd, Fin.val_last, List.take_of_length_le (by simp)]
      exact Surface.surfaceGroup.prod_handles.symm
    rw [h1, h0] at h2
    linear_combination (norm := abel) h2
  · simp only [map_add, map_sub, e, f, Fin.partialProd_succ]
    have hab : handle i * (Surface.surfaceGroup.genB i * Surface.surfaceGroup.genA i) =
        Surface.surfaceGroup.genA i * Surface.surfaceGroup.genB i := by
      simp [handle, mul_assoc]
    rw [hab]
    abel

/-- The area of the first handle is `1` on the fundamental cycle. -/
theorem area_surfaceCycle {G B : Type} [Group G] [Group B] {n : ℕ} {ι : Fibre n →* B}
    {f : B →* Torus} (hf : ∀ v, f (ι v) = firstHandle n v) :
    chainEval (fun x => area (f ∘ x)) (surfaceCycle (G := G) ι) = 1 := by
  have hh : ∀ i : Fin (n + 1), firstHandle n (handle i) = 1 := fun i => by
    simp only [handle, map_mul, map_inv]
    rw [mul_comm (firstHandle n (Surface.surfaceGroup.genA i))]
    group
  simp only [surfaceCycle, map_sum, map_add, map_sub, chainEval_single, area, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hf, hh]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [firstHandle]
  · intro i _ hi
    simp [firstHandle, hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The area of another coordinate is zero on the fundamental cycle. -/
theorem area_surfaceCycle_zero {G B : Type} [Group G] [Group B] {n : ℕ} {ι : Fibre n →* B}
    {f : B →* Torus} (hf : ∀ v, f (ι v) = 1) :
    chainEval (fun x => area (f ∘ x)) (surfaceCycle (G := G) ι) = 0 := by
  simp [surfaceCycle, chainEval_single, area, hf]

/-- The product of the torus with the surface, over the torus. -/
abbrev proj (n : ℕ) : Torus × Fibre n →* Torus := MonoidHom.fst _ _

/-- The coordinates of the first handle on the product. -/
abbrev fibreCoord (n : ℕ) : Torus × Fibre n →* Torus :=
  (firstHandle n).comp (MonoidHom.snd _ _)

/-- The pull-back of the area along a homomorphism. -/
def pulled {B : Type} [Group B] (f : B →* Torus) : cocycles (Rep.trivial ℚ B ℚ) 2 :=
  cocyclesMap (A := Rep.trivial ℚ Torus ℚ) (B := Rep.trivial ℚ B ℚ) f (𝟙 _) 2 areaCocycle

theorem pulled_apply {B : Type} [Group B] (f : B →* Torus) (y : Fin 2 → B) :
    iCocycles (Rep.trivial ℚ B ℚ) 2 (pulled f) y = area (f ∘ y) :=
  (congrFun (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (cochainsMap (A := Rep.trivial ℚ Torus ℚ) (B := Rep.trivial ℚ B ℚ) f (𝟙 _)) 2)
      areaCocycle) y).trans (areaCocycle_apply _)

/-- The area class of the fibre on the product. -/
def fibreArea (n : ℕ) : groupCohomology (Rep.trivial ℚ (Torus × Fibre n) ℚ) 2 :=
  π _ 2 (pulled (fibreCoord n))

/-- The area class of the base on the product. -/
def baseArea (n : ℕ) : groupCohomology (Rep.trivial ℚ (Torus × Fibre n) ℚ) 2 :=
  π _ 2 (pulled (proj n))

/-- The kernel of the projection is the surface group. -/
def kerEquiv (n : ℕ) : Fibre n ≃* (proj n).ker where
  toFun γ := ⟨(1, γ), rfl⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext (show (1 : Torus) = x.1.1 from x.2.symm) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (one_mul _).symm rfl)

/-- The values of the two areas on the fundamental cycle of the fibre. -/
theorem values_surfaceCycle (n : ℕ) :
    chainEval (iCocycles _ 2 (pulled (fibreCoord n)))
        (surfaceCycle (G := Torus) (MonoidHom.inr Torus (Fibre n))) = (1 : ℚ) ∧
      chainEval (iCocycles _ 2 (pulled (proj n)))
        (surfaceCycle (G := Torus) (MonoidHom.inr Torus (Fibre n))) = (0 : ℚ) := by
  rw [show ⇑(iCocycles _ 2).hom (pulled (fibreCoord n)) = fun x => area (fibreCoord n ∘ x) from
      funext (pulled_apply _),
    show ⇑(iCocycles _ 2).hom (pulled (proj n)) = fun x => area (proj n ∘ x) from
      funext (pulled_apply _)]
  exact ⟨area_surfaceCycle fun _ => rfl, area_surfaceCycle_zero fun _ => rfl⟩

/-- On the product with the surface of genus `n + 1 ≥ 2`, one transfer starts at the fundamental
class on which `a ± b` both take the value `2 - 2g`, and the integrals of the squares of `a + b`
and `a - b` along it differ by `4 (2 - 2g) b`. -/
theorem kappa_one_difference (n : ℕ) (hn : 1 ≤ n) : ∃ T κ κ',
    IsFibreValue (proj n) (fibreArea n + baseArea n) (T 0 ![]) (2 - 2 * ((n + 1 : ℕ) : ℚ)) ∧
    IsFibreValue (proj n) (fibreArea n - baseArea n) (T 0 ![]) (2 - 2 * ((n + 1 : ℕ) : ℚ)) ∧
    IsFibreIntegral (proj n) T (cupPow (fibreArea n + baseArea n) 1) κ ∧
    IsFibreIntegral (proj n) T (cupPow (fibreArea n - baseArea n) 1) κ' ∧
      κ - κ' = (4 * (2 - 2 * ((n + 1 : ℕ) : ℚ))) • areaClass := by
  have hp : Function.Surjective (proj n) := fun x => ⟨(x, 1), rfl⟩
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup ℚ (by omega) (kerEquiv n)
  have hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial ℚ (proj n).ker ℚ) i) :=
    fun i hi => isZero_groupHomology_surfaceGroup ℚ (by omega) (kerEquiv n) _ hi
  set r : ℚ := 2 - 2 * ((n + 1 : ℕ) : ℚ)
  have hr : r ≠ 0 := two_sub_ne_zero (by omega)
  let za := pulled (fibreCoord n)
  let zb := pulled (proj n)
  set s : FibreChain ℚ Torus (Torus × Fibre n) 2 :=
    surfaceCycle (G := Torus) (MonoidHom.inr Torus (Fibre n))
  have hs : fibreBoundary (proj n) 1 s = 0 := surfaceCycle_cycle fun _ => rfl
  have hsa : chainEval (iCocycles _ 2 za) s = 1 := (values_surfaceCycle n).1
  have hsb : chainEval (iCocycles _ 2 zb) s = 0 := (values_surfaceCycle n).2
  have hz : fibreBoundary (proj n) 1 (r • s) = 0 := by rw [map_smul, hs, smul_zero]
  have hcomm : ∀ x : Torus, fibreBoundary (proj n) 1 (translate x (r • s)) = 0 := fun x => by
    apply (toInduced ℚ Torus (Torus × Fibre n) 1).injective
    rw [toInduced_fibreBoundary, toInduced_translate, translateChain, Rep.hom_comm_apply,
      ← toInduced_fibreBoundary, hz]
    simp
  obtain ⟨T, hT, hT0⟩ := exists_isTransfer hp hvan hz fun x =>
    exists_fibreBoundary_eq hp e₂ za hs (by rw [hsa]; exact one_ne_zero)
      (by rw [map_sub, hcomm, hz, sub_zero]) (by rw [map_sub, chainEval_translate, sub_self])
  have hval : ∀ (c : ℚ), IsFibreValue (proj n) ((fibreArea n) + c • (baseArea n)) (T 0 ![]) r :=
      fun c => by
    refine ⟨hT.1 _, za + c • zb, by rw [map_add, map_smul]; rfl, ?_⟩
    rw [hT0, map_add, map_smul (iCocycles _ 2).hom]
    refine (chainEval_add _ _ _).trans ?_
    rw [map_smul, map_smul, hsa]
    have h0 : chainEval (c • iCocycles _ 2 zb) s = 0 := by
      rw [chainEval_smul, hsb, mul_zero]
    rw [h0]
    simp
  obtain ⟨κ, hκ⟩ := hT.exists_isTransferIntegral (cupPow ((fibreArea n) + (baseArea n)) 1)
  obtain ⟨κ', hκ'⟩ := hT.exists_isTransferIntegral (cupPow ((fibreArea n) - (baseArea n)) 1)
  have hplus := hval 1
  have hminus := hval (-1)
  rw [one_smul] at hplus
  rw [neg_one_smul, ← sub_eq_add_neg] at hminus
  refine ⟨T, κ, κ', hplus, hminus, isFibreIntegral_of_value hp (by omega) (kerEquiv n) hr hplus hκ,
    isFibreIntegral_of_value hp (by omega) (kerEquiv n) hr hplus hκ', ?_⟩
  -- the product of the two areas integrates to the area of the base
  obtain ⟨w, hw⟩ := exists_cocycle_pullCochain (proj n) (hT.transferHom_comm 2) (cocycleMul za zb)
  have hcap : π (Rep.trivial ℚ Torus ℚ) 2 w = r • areaClass := by
    refine π_pullCochain_cap (p := (proj n)) hT.transferHom_comm za r (fun x => ?_) areaCocycle w ?_
    · rw [pullCochain_transferHom]
      show chainEval _ (T 0 x) = r
      rw [Subsingleton.elim x ![], hT0, map_smul, hsa, smul_eq_mul, mul_one]
    · rw [hw]
      congr 1
      funext x
      rw [cocycleMul_apply]
      congr 1
      · refine congrArg _ (funext fun i => ?_)
        fin_cases i <;> rfl
      · rw [pulled_apply, areaCocycle_apply]
        congr 1
        funext i
        fin_cases i <;> rfl
  rw [pullCochain_transferHom] at hw
  obtain ⟨-, f, u, hf, hu, he⟩ := hκ
  obtain ⟨-, f', u', hf', hu', he'⟩ := hκ'
  have hd : IsTransferIntegral (proj n) T
      (cupPow ((fibreArea n) + (baseArea n)) 1 - cupPow ((fibreArea n) - (baseArea n)) 1)
      (κ - κ') := by
    refine ⟨hT, f - f', u - u', by rw [map_sub, hf, hf'], by rw [map_sub, hu, hu'], fun x => ?_⟩
    rw [map_sub, map_sub]
    show iCocycles _ _ u x - iCocycles _ _ u' x = _
    rw [he, he', sub_eq_iff_eq_add, ← chainEval_add]
    exact congrArg (fun φ => chainEval φ _) (sub_add_cancel _ _).symm
  have h4 : cupPow ((fibreArea n) + (baseArea n)) 1 - cupPow ((fibreArea n) - (baseArea n)) 1 =
      (4 : ℚ) • π (Rep.trivial ℚ (Torus × Fibre n) ℚ) (2 + 2) (cocycleMul za zb) := by
    rw [(cupPow_values _).2, (cupPow_values _).2,
      ← trivialCup_π za zb (cocycleMul za zb) (cocycleMul_apply za zb)]
    have hc : trivialCup 2 2 (baseArea n) (fibreArea n) =
        trivialCup 2 2 (fibreArea n) (baseArea n) := by
      rw [trivialCup_graded_comm (baseArea n) (fibreArea n)]
      simp [castDegree, Even.neg_one_pow (show Even (2 * 2) by decide)]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hc]
    show _ = (4 : ℚ) • trivialCup 2 2 (fibreArea n) (baseArea n)
    module
  have hi : IsTransferIntegral (proj n) T
      (cupPow ((fibreArea n) + (baseArea n)) 1 - cupPow ((fibreArea n) - (baseArea n)) 1)
      ((4 * r) • areaClass) := by
    refine ⟨hT, (4 : ℚ) • cocycleMul za zb, (4 : ℚ) • w, ?_, ?_, fun x => ?_⟩
    · rw [map_smul, h4]
    · rw [map_smul, hcap, smul_smul]
    · rw [map_smul, map_smul]
      show (4 : ℚ) • iCocycles _ _ w x = _
      rw [hw, smul_eq_mul]
      exact (chainEval_smul _ _ _).symm
  exact hd.unique hi

/-- The area class of the torus is not zero. -/
theorem areaClass_ne_zero : areaClass ≠ 0 := by
  intro h
  have hs : fibreBoundary (1 : Torus →* PUnit) 1 (square (MonoidHom.id Torus)) = 0 :=
    square_cycle fun _ => rfl
  have h1 : IsFibreValue (1 : Torus →* PUnit) areaClass (square (MonoidHom.id Torus)) (1 : ℚ) :=
    ⟨hs, areaCocycle, rfl, by
      simp only [square, map_sub, chainEval_single]
      rw [areaCocycle_apply, areaCocycle_apply]
      simp [area]⟩
  have h0 : IsFibreValue (1 : Torus →* PUnit) areaClass (square (MonoidHom.id Torus)) (0 : ℚ) :=
    ⟨hs, 0, by rw [map_zero, h], by rw [map_zero]; exact chainEval_zero _⟩
  exact one_ne_zero (h1.unique h0)

/-- Some integral of the square of a two-class along the fibre is not zero. -/
theorem exists_square_integral_ne_zero :
    ∃ (G B : Type) (_ : Group G) (_ : Group B) (p : B →* G)
      (ev : groupCohomology (Rep.trivial ℚ B ℚ) 2)
      (T : ∀ n : ℕ, (Fin n → G) → FibreChain ℚ G B (n + 2))
      (κ : groupCohomology (Rep.trivial ℚ G ℚ) (2 * 1)),
      IsFibreIntegral p T (cupPow ev 1) κ ∧ κ ≠ 0 := by
  obtain ⟨T, κ, κ', -, -, h, h', e⟩ := kappa_one_difference 1 le_rfl
  by_cases h0 : κ = 0
  · refine ⟨_, _, _, _, proj 1, _, T, κ', h', fun h1 => ?_⟩
    rw [h0, h1, sub_zero, eq_comm, smul_eq_zero] at e
    exact e.elim (by norm_num) areaClass_ne_zero
  · exact ⟨_, _, _, _, proj 1, _, T, κ, h, h0⟩

end Torus

/-- A class of degree zero that vanishes has a vanishing cocycle: there are no coboundaries. -/
theorem iCocycles_zero_of_π_eq_zero {G : Type} [Group G] {w : cocycles (Rep.trivial ℚ G ℚ) 0}
    (h : π (Rep.trivial ℚ G ℚ) 0 w = 0) (x : Fin 0 → G) :
    iCocycles (Rep.trivial ℚ G ℚ) 0 w x = 0 := by
  rw [TrivialCup.π_eq_zero_iff] at h
  obtain ⟨v, hv⟩ := h
  rw [← hv, iCocycles_toCocycles, (inhomogeneousCochains _).shape _ _ (by simp)]
  rfl

section Universal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {g i : ℕ}

/-- `κ₀` of a surface is the constant `2 - 2g`. -/
theorem isKappaClass_zero_value
    {κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * 0)}
    (h : IsKappaClass o g 0 κ) : ∃ w, π (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) 0 w = κ ∧
      ∀ x, iCocycles (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) 0 w x = 2 - 2 * (g : ℚ) := by
  obtain ⟨S', _, _, _, Sg, x, cap, -, -, -, -, e, -, -, -, ev, -, r, ⟨-, rfl⟩, T, hv, -, -, hT, f,
    w, hf, hw, he⟩ := h
  refine ⟨w, hw, fun z => ?_⟩
  obtain rfl : z = ![] := Subsingleton.elim _ _
  exact IsFibreValue.unique ⟨hT.1 _, f, hf, (he ![]).symm⟩ hv

/-- In genus at most one there are no classes. -/
theorem not_isKappaClass_of_genus_le_one (hg : g ≤ 1)
    (κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)) :
    ¬ IsKappaClass o g i κ := by
  rintro ⟨S', _, _, _, Sg, x, cap, -, -, -, -, e, -, -, -, ev, -, r, hr, -⟩
  exact not_isFibreEulerNumber_of_le_one g r hg hr

/-- The universal bundle of capped surfaces maps onto its base: capping gives a section. -/
theorem bundleProj_surjective {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
    (o' : Manifold.Orientation (𝓡 2) S') (x : S')
    (cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')) :
    Function.Surjective (bundleProj o o' x cap) :=
  fun φ => ⟨⟨(φ, cap φ), rfl⟩, rfl⟩

/-- A surface without boundary has no such class. -/
theorem not_isKappaClass_of_boundaryless [BoundarylessManifold I S]
    (κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)) :
    ¬ IsKappaClass o g i κ := by
  rintro ⟨S', _, _, _, Sg, x, cap, -, -, -, -, e, -, -, -, ev, ⟨-, t, -, ⟨a, f, -, -, -, hbd, -⟩, -⟩,
    -⟩
  have h := hbd ⟨((1 : Circle), (⊥ : Set.Icc (0 : ℝ) 1)), Set.Icc.coe_bot (0 : ℝ) 1, rfl⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h

/-- `κ₀` does not depend on the choices: a surface has at most one class of degree zero, whatever
the capping. -/
theorem isKappaClass_zero_unique
    {κ κ' : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * 0)}
    (h : IsKappaClass o g 0 κ) (h' : IsKappaClass o g 0 κ') : κ = κ' := by
  obtain ⟨w, rfl, hw⟩ := isKappaClass_zero_value h
  obtain ⟨w', rfl, hw'⟩ := isKappaClass_zero_value h'
  refine congrArg _ ((ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance ?_)
  funext x
  exact (hw x).trans (hw' x).symm

/-- In genus at least two `κ₀` is not zero. -/
theorem isKappaClass_zero_ne_zero (hg : 2 ≤ g)
    {κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * 0)}
    (h : IsKappaClass o g 0 κ) : κ ≠ 0 := by
  rintro rfl
  obtain ⟨w, hw, hx⟩ := isKappaClass_zero_value h
  have : (2 : ℚ) ≤ g := by exact_mod_cast hg
  have h0 := hx ![]
  rw [iCocycles_zero_of_π_eq_zero hw] at h0
  linarith

end Universal

section OneBoundary

/-- **The value on the positively marked fundamental cycle of the fibre is `2 - 2g`**, for every
vertical Euler class of a capping: the generators are pushes of the point along loops in which
the boundary, oriented by the surface, is the product of the commutators. -/
theorem exists_fibreValue_capping {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ} (hS : Surface.IsOfType S (n + 1) 1 0)
    {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
    [IsManifold (𝓡 2) ∞ S'] (Sg : Surface.ClosedOriented S' (n + 1)) {e : S → S'} {x : S'}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod Sg.orientation ({x} : Set S')}
    (he : IsGluingOn o Sg.orientation e 0 1) (hx : x ∉ Set.range e)
    (hcap : IsPointedExtensionHom o Sg.orientation x cap e)
    {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o Sg.orientation x cap) ℚ) 2}
    (hev : IsVerticalEulerClass o Sg.orientation x cap ev) :
    haveI := Sg.isOfType.t2Space
    ∃ (b : Circle × Set.Icc (0 : ℝ) 1 → S) (hb : Topology.IsEmbedding b)
      (μ : FundamentalGroup S (b (1, ⊥)) ≃* FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))
      (δ : Path x (e (b (1, ⊥)))) (ι : Fibre n →* bundleGroup o Sg.orientation x cap),
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
      Set.range (bottomCircle hb.continuous) = (𝓡∂ 2).boundary S ∧
      μ (bottomClass hb.continuous rfl) = Surface.surfaceRelator (n + 1) ∧
      (∀ s, δ s ∈ closure (Set.range e)ᶜ) ∧
      (∀ v, (ι (PresentedGroup.mk _ v) :
          Surface.Mod o (∅ : Set S) × Surface.Mod Sg.orientation ({x} : Set S')) =
        (1, Surface.Mod.pointPush Sg.orientation x BoundarylessManifold.isInteriorPoint
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm
            (FundamentalGroup.map ⟨e, he.1.continuous⟩ (b (1, ⊥)) (μ.symm v))))) ∧
      ι.range = (bundleProj o Sg.orientation x cap).ker ∧
      IsFibreValue (bundleProj o Sg.orientation x cap) ev (surfaceCycle ι)
        (2 - 2 * ((n + 1 : ℕ) : ℚ)) := by
  obtain ⟨ι, z, hsum, hz, ⟨b, hb, μ, δ, hbo, hr, hμ, hδ, hι⟩, hrange, -⟩ :=
    SurfaceBundleSanity.euler_fibre_value hS Sg.isOfType (by omega) he hx hcap hev
  refine ⟨b, hb, μ, δ, ι, hbo, hr, hμ, hδ, hι, hrange,
    surfaceCycle_cycle fun v => MonoidHom.mem_ker.1 (hrange ▸ ⟨v, rfl⟩), z, hz,
    Eq.trans ?_ hsum⟩
  have hh : ∀ i, ι (handle i) = ι (Surface.surfaceGroup.genA i) * ι (Surface.surfaceGroup.genB i) *
      (ι (Surface.surfaceGroup.genB i) * ι (Surface.surfaceGroup.genA i))⁻¹ := fun i => by
    simp only [handle, map_mul, map_inv, mul_inv_rev, mul_assoc]
  have hP : ∀ j, ι (Fin.partialProd handle j) = Fin.partialProd (fun i =>
      ι (Surface.surfaceGroup.genA i) * ι (Surface.surfaceGroup.genB i) *
      (ι (Surface.surfaceGroup.genB i) * ι (Surface.surfaceGroup.genA i))⁻¹) j := fun j => by
    induction j using Fin.induction with
    | zero => simp
    | succ i ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, ih, hh]
  simp only [SurfaceBundleSanity.cycleSum, surfaceCycle, map_sum, map_add, map_sub,
    chainEval_single, hh, hP, map_mul, one_mul]

/-- For one capping the classes exist in every degree and do not depend on the choices of the
gluing, the Euler class and the transfer: the bundle has exactly one class of each degree. -/
theorem existsUnique_isKappaClass_capping {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
    [IsManifold (𝓡 2) ∞ S'] (Sg : Surface.ClosedOriented S' g) {e : S → S'} {x : S'}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod Sg.orientation ({x} : Set S')}
    (he : IsGluingOn o Sg.orientation e 0 1) (hx : x ∉ Set.range e)
    (hcap : IsPointedExtensionHom o Sg.orientation x cap e)
    {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o Sg.orientation x cap) ℚ) 2}
    (hev : IsVerticalEulerClass o Sg.orientation x cap ev) (i : ℕ) :
    ∃! κ, IsKappaClassOfBundle o Sg x cap i κ := by
  obtain ⟨f⟩ := SurfaceBundleSanity.nonempty_fibre_mulEquiv hS Sg.isOfType hg he hx hcap hev
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨b, hb, μ, δ, ι, -, -, -, -, -, -, hι⟩ := exists_fibreValue_capping hS Sg he hx hcap hev
  have hp := bundleProj_surjective Sg.orientation x cap
  obtain ⟨κ, ⟨T, hv, hκ⟩, hu⟩ := existsUnique_isKappaIntegral hp (by omega) f
    ⟨_, _, two_sub_ne_zero hg, hι⟩ i
  refine ⟨κ, ⟨e, he, hx, hcap, ev, hev, _, ⟨hg, rfl⟩, T, hv,
    isFibreIntegral_of_value hp (by omega) f (two_sub_ne_zero hg) hv hκ⟩, ?_⟩
  rintro κ' ⟨e', -, -, -, ev', hev', r, ⟨-, rfl⟩, T', hv', -, -, hκ'⟩
  obtain rfl := SurfaceBundleSanity.euler_unique hS (by omega) hev hev'
  exact hu κ' ⟨T', hv', hκ'⟩

/-- **The orientation of the fibre is the one of the surface, with no factor**: the class of a
capping is the integral of the power of the Euler class along a transfer that starts at the
fundamental cycle of the fibre marked positively by the boundary, and along every such transfer
it is the only one. -/
theorem isKappaClassOfBundle_positive_cycle {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {n i : ℕ} (hS : Surface.IsOfType S (n + 1) 1 0)
    {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
    [IsManifold (𝓡 2) ∞ S'] (Sg : Surface.ClosedOriented S' (n + 1)) {e : S → S'} {x : S'}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod Sg.orientation ({x} : Set S')}
    (he : IsGluingOn o Sg.orientation e 0 1) (hx : x ∉ Set.range e)
    (hcap : IsPointedExtensionHom o Sg.orientation x cap e)
    {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o Sg.orientation x cap) ℚ) 2}
    (hev : IsVerticalEulerClass o Sg.orientation x cap ev)
    {κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)}
    (h : IsKappaClassOfBundle o Sg x cap i κ) :
    haveI := Sg.isOfType.t2Space
    ∃ (b : Circle × Set.Icc (0 : ℝ) 1 → S) (hb : Topology.IsEmbedding b)
      (μ : FundamentalGroup S (b (1, ⊥)) ≃* FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))
      (δ : Path x (e (b (1, ⊥)))) (ι : Fibre n →* bundleGroup o Sg.orientation x cap),
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
      Set.range (bottomCircle hb.continuous) = (𝓡∂ 2).boundary S ∧
      μ (bottomClass hb.continuous rfl) = Surface.surfaceRelator (n + 1) ∧
      (∀ s, δ s ∈ closure (Set.range e)ᶜ) ∧
      (∀ v, (ι (PresentedGroup.mk _ v) :
          Surface.Mod o (∅ : Set S) × Surface.Mod Sg.orientation ({x} : Set S')) =
        (1, Surface.Mod.pointPush Sg.orientation x BoundarylessManifold.isInteriorPoint
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm
            (FundamentalGroup.map ⟨e, he.1.continuous⟩ (b (1, ⊥)) (μ.symm v))))) ∧
      (∃ T, (∃ d, fibreBoundary (bundleProj o Sg.orientation x cap) 2 d =
          T 0 ![] - surfaceCycle ι) ∧
        IsFibreIntegral (bundleProj o Sg.orientation x cap) T (cupPow ev i) κ) ∧
      ∀ T κ', (∃ d, fibreBoundary (bundleProj o Sg.orientation x cap) 2 d =
          T 0 ![] - surfaceCycle ι) →
        IsFibreIntegral (bundleProj o Sg.orientation x cap) T (cupPow ev i) κ' → κ' = κ := by
  obtain ⟨e', -, -, -, ev', hev', r, ⟨hg, rfl⟩, T, hv, hgen, hfree, hT⟩ := h
  obtain rfl := SurfaceBundleSanity.euler_unique hS (by omega) hev hev'
  obtain ⟨f⟩ := SurfaceBundleSanity.nonempty_fibre_mulEquiv hS Sg.isOfType hg he hx hcap hev
  obtain ⟨b, hb, μ, δ, ι, hbo, hr, hμ, hδ, hι, -, hs⟩ :=
    exists_fibreValue_capping hS Sg he hx hcap hev
  have hp := bundleProj_surjective Sg.orientation x cap
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup ℚ (show 1 ≤ n + 1 by omega) f
  obtain ⟨hs₀, z, hz, hzs⟩ := hs
  have hzT : chainEval (iCocycles _ 2 z) (T 0 ![]) = 2 - 2 * ((n + 1 : ℕ) : ℚ) :=
    IsFibreValue.unique ⟨hv.1, z, hz, rfl⟩ hv
  have hd : ∃ d, fibreBoundary (bundleProj o Sg.orientation x cap) 2 d =
      T 0 ![] - surfaceCycle ι :=
    exists_fibreBoundary_eq hp e₂ z hs₀ (hzs.symm ▸ two_sub_ne_zero hg)
      (by rw [map_sub, hs₀, hv.1, sub_zero]) (by rw [map_sub, hzT, hzs, sub_self])
  refine ⟨b, hb, μ, δ, ι, hbo, hr, hμ, hδ, hι, ⟨T, hd, hgen, hfree, hT⟩, ?_⟩
  rintro T' κ' ⟨d', hd'⟩ ⟨-, -, hT'⟩
  obtain ⟨d, hd⟩ := hd
  exact hT'.eq_of_boundary hp
    (fun j hj => isZero_groupHomology_surfaceGroup ℚ (show 1 ≤ n + 1 by omega) f _ hj) hT
    ⟨d' - d, by rw [map_sub, hd, hd']; abel⟩

/-- **The classes are those of the surface**: two of them in one degree are equal, whatever the
capped surfaces, gluings, marked points, cappings, Euler classes and transfers behind them. -/
theorem unique_isKappaClass {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {g i : ℕ} (hS : Surface.IsOfType S g 1 0)
    {κ κ' : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)}
    (h : IsKappaClass o g i κ) (h' : IsKappaClass o g i κ') : κ = κ' :=
  IsKappaClass.eq hS h h'

/-- A class of degree zero in genus two is not zero. -/
theorem kappa_zero_ne_zero_genus_two :
    ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * 0)),
      IsKappaClass o 2 0 κ → κ ≠ 0 :=
  fun _ _ _ _ _ _ h => isKappaClass_zero_ne_zero le_rfl h

/-- **`κ₀` is the Euler number of the fibre**: on each surface it is the constant cocycle with an
Euler number of genus `g` as value, which is `-2` in genus two and `-4` in genus three; the
sphere and the torus have none. -/
theorem kappa_zero_eulerNumbers :
    (∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (g : ℕ)
      (κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * 0)),
      IsKappaClass o g 0 κ → ∃ w, π (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) 0 w = κ ∧
        ∀ x, IsFibreEulerNumber g
          (iCocycles (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) 0 w x)) ∧
    IsFibreEulerNumber 2 (-2) ∧ (∀ r : ℚ, IsFibreEulerNumber 3 r ↔ r = -4) ∧
      ∀ (g : ℕ) (r : ℚ), g ≤ 1 → ¬ IsFibreEulerNumber g r := by
  refine ⟨fun S _ _ _ o g κ h => ?_, isFibreEulerNumber_two, isFibreEulerNumber_three,
    not_isFibreEulerNumber_of_le_one⟩
  obtain ⟨w, hw, hx⟩ := isKappaClass_zero_value h
  have hg : 2 ≤ g := by
    by_contra hg
    exact not_isKappaClass_of_genus_le_one (by omega) κ h
  exact ⟨w, hw, fun x => ⟨hg, hx x⟩⟩

/-- **`κ₁` integrates a square**: the class of a capping in degree one is an integral of
`ev ∪ ev` for its vertical Euler class, and such integrals of squares are not all zero. -/
theorem kappa_one_square_integral :
    (∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (g : ℕ)
      (Sg : Surface.ClosedOriented (Surface.standard g) g) (x : Surface.standard g)
      (cap : Surface.Mod o (∅ : Set S) →*
        Surface.Mod Sg.orientation ({x} : Set (Surface.standard g)))
      (κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * 1)),
      IsKappaClassOfBundle o Sg x cap 1 κ → ∃ ev T,
        IsVerticalEulerClass o Sg.orientation x cap ev ∧
          IsFibreIntegral (bundleProj o Sg.orientation x cap) T (n := 2 * 1)
            (groupCohomology.trivialCup 2 2 ev ev) κ) ∧
    ∃ (G B : Type) (_ : Group G) (_ : Group B) (p : B →* G)
      (ev : groupCohomology (Rep.trivial ℚ B ℚ) 2)
      (T : ∀ n : ℕ, (Fin n → G) → FibreChain ℚ G B (n + 2))
      (κ : groupCohomology (Rep.trivial ℚ G ℚ) (2 * 1)),
      IsFibreIntegral p T (cupPow ev 1) κ ∧ κ ≠ 0 := by
  refine ⟨fun S _ _ _ o g Sg x cap κ h => ?_, exists_square_integral_ne_zero⟩
  obtain ⟨e, -, -, -, ev, hev, r, -, T, -, hT⟩ := h
  exact ⟨ev, T, hev, hT⟩

/-- **Every surface has its classes**: a surface of genus at least two with one boundary circle
has exactly one class in each degree. -/
theorem existsUnique_isKappaClass {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ} (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    (i : ℕ) : ∃! κ, IsKappaClass o g i κ := by
  let Sg := Surface.Hyperelliptic.standardClosedOriented g
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  obtain ⟨e, x, cap, he, hx, hcap⟩ :=
    exists_isPointedExtensionHom o hS Sg.orientation Sg.isOfType
  obtain ⟨ev, hev, -⟩ := existsUnique_isVerticalEulerClass hS (by omega) he hx hcap
  obtain ⟨κ, hκ, -⟩ := existsUnique_isKappaClass_capping hS hg Sg he hx hcap hev i
  have h : IsKappaClass o g i κ := ⟨_, _, _, _, Sg, x, cap, e, he, hx, hcap, hκ⟩
  exact ⟨κ, h, fun _ h' => h'.eq hS h⟩

/-- **Classes exist**: every genus at least two has a surface with one boundary circle, and its
class in degree zero is not zero. -/
theorem exists_surface_kappa (g : ℕ) (hg : 2 ≤ g) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S),
      Surface.IsOfType S g 1 0 ∧ ∃ κ, IsKappaClass o g 0 κ ∧ κ ≠ 0 := by
  obtain ⟨W, -, hW⟩ := exists_isOfType_one_circle g
  obtain ⟨κ, hκ, -⟩ := existsUnique_isKappaClass W.orientation hW hg 0
  exact ⟨_, _, _, _, W.orientation, hW, κ, hκ, isKappaClass_zero_ne_zero hg hκ⟩

/-- Pushing the fundamental cycle forward. -/
theorem pushChain_surfaceCycle {G B G' B' : Type} [Group G] [Group B] [Group G'] [Group B']
    (φ : G →* G') (ψ : B →* B') {n : ℕ} (ι : Fibre n →* B) :
    pushChain φ ψ 2 (surfaceCycle (G := G) ι) = surfaceCycle (ψ.comp ι) := by
  have e (u v : Fibre n) : pushChain φ ψ 2 (Finsupp.single (1, ![ι u, ι v]) (1 : ℚ)) =
      Finsupp.single (1, ![ψ.comp ι u, ψ.comp ι v]) 1 := by
    refine Finsupp.mapDomain_single.trans (congrArg (Finsupp.single · 1) (Prod.ext (map_one φ) ?_))
    funext j
    fin_cases j <;> rfl
  simp only [surfaceCycle, map_sum, map_add, map_sub, e]

/-- **`κᵢ` is Morita's class `eᵢ`**, whatever the capping: exactly one class `c` of `Mod(S', x)` is
killed by capping and has the value `2 - 2g` on the fibre of `Mod(S', x) → Mod(S')`, marked
positively by the boundary of `S`; the power `c ^ (i + 1)` has exactly one integral `K` along this
fibre; and `κᵢ` is `K` pulled back by capping and forgetting the point. -/
theorem isKappaClass_iff_closed {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ} (hn : 1 ≤ n) (hS : Surface.IsOfType S (n + 1) 1 0)
    {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
    [IsManifold (𝓡 2) ∞ S'] (Sg : Surface.ClosedOriented S' (n + 1)) {e : S → S'} {x : S'}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod Sg.orientation ({x} : Set S')}
    (he : IsGluingOn o Sg.orientation e 0 1) (hx : x ∉ Set.range e)
    (hcap : IsPointedExtensionHom o Sg.orientation x cap e) :
    haveI := Sg.isOfType.t2Space
    let p := forgetMarked Sg.orientation ({x} : Set S')
    ∃ (ι : Fibre n →* bundleGroup o Sg.orientation x cap) (c : _),
      SurfaceBundleSanity.IsMarkedFibre ⟨e, he.1.continuous⟩ ι ∧
      (∀ c', groupCohomology.map cap (TrivialCupSanity.resTrivial cap) 2 c' = 0 ∧
        IsFibreValue p c' (surfaceCycle ((bundlePoint o Sg.orientation x cap).comp ι))
          (2 - 2 * ((n + 1 : ℕ) : ℚ)) ↔ c' = c) ∧
      ∀ i, ∃ K, (∀ K', (∃ T, IsFibreValue p c (T 0 ![]) (2 - 2 * ((n + 1 : ℕ) : ℚ)) ∧
          IsFibreIntegral p T (cupPow c i) K') ↔ K' = K) ∧
        ∀ κ, IsKappaClass o (n + 1) i κ ↔
          κ = groupCohomology.map (p.comp cap) (TrivialCupSanity.resTrivial _) (2 * i) K := by
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  obtain ⟨ev, hev, -⟩ := existsUnique_isVerticalEulerClass hS (by omega) he hx hcap
  obtain ⟨-, t, c, ht, hc, rfl⟩ := id hev
  obtain ⟨b, hb, μ, δ, ι, hbo, hr, hμ, hδ, hι, -, hv⟩ :=
    exists_fibreValue_capping hS Sg he hx hcap hev
  have hψ : (forgetMarked Sg.orientation {x}).comp (bundlePoint o Sg.orientation x cap) =
      ((forgetMarked Sg.orientation {x}).comp cap).comp (bundleProj o Sg.orientation x cap) :=
    MonoidHom.ext fun u => u.2.symm
  have hv' := hv.pushChain hψ
  rw [pushChain_surfaceCycle] at hv'
  refine ⟨ι, c, ⟨b, hb, μ, δ, hbo, hr, hμ, hδ, hι⟩, fun c' => ⟨fun ⟨h0, h⟩ => ?_, ?_⟩, fun i => ?_⟩
  · obtain ⟨s, rfl⟩ := (hc.map_eq_zero_iff c').1 h0
    obtain rfl : s = 1 := mul_right_cancel₀ (two_sub_ne_zero (by omega))
      (((hv'.smul s).unique h).trans (one_mul _).symm)
    exact one_smul _ _
  · rintro rfl
    exact ⟨(hc.map_eq_zero_iff c').2 ⟨1, (one_smul _ _).symm⟩, hv'⟩
  · obtain ⟨κ, hκ, -⟩ := existsUnique_isKappaClass_capping hS (by omega) Sg he hx hcap hev i
    obtain ⟨K, hK, rfl⟩ := hκ.exists_eq_map_forgetMarked hS ht hc
    have h := (⟨_, _, _, _, Sg, x, cap, e, he, hx, hcap, hκ⟩ : IsKappaClass o (n + 1) i _)
    exact ⟨K, hK, fun κ' => ⟨fun h' => h'.eq hS h, fun h' => h' ▸ h⟩⟩

/-- Cocycles in equal degrees with the same values. -/
theorem exists_cast_cocycle {G : Type} [Group G] {m n : ℕ} (h : m = n)
    (z : cocycles (Rep.trivial ℚ G ℚ) m) :
    ∃ t : cocycles (Rep.trivial ℚ G ℚ) n, ∀ x : Fin n → G,
      iCocycles _ n t x = iCocycles (Rep.trivial ℚ G ℚ) m z (fun i => x ⟨i, by omega⟩) := by
  subst h
  exact ⟨z, fun _ => rfl⟩

/-- **The projection formula for a transfer**: it sends `p^* b ∪ e` to `r b` for the value `r` of
`e` on the fibre. -/
theorem isTransferIntegral_projection {G B : Type} [Group G] [Group B] {p : B →* G}
    {T : ∀ n : ℕ, (Fin n → G) → FibreChain ℚ G B (n + 2)} (hT : IsTransfer p T)
    {e : groupCohomology (Rep.trivial ℚ B ℚ) 2} {r : ℚ} (hv : IsFibreValue p e (T 0 ![]) r)
    {n : ℕ} (b : groupCohomology (Rep.trivial ℚ G ℚ) n) :
    IsTransferIntegral p T
      (trivialCup n 2 (groupCohomology.map p (TrivialCupSanity.resTrivial p) n b) e) (r • b) := by
  obtain ⟨-, z, rfl, hzv⟩ := hv
  induction b using groupCohomology_induction_on with | h v => ?_
  let pv := cocyclesMap p (TrivialCupSanity.resTrivial p) n v
  have hpv : groupCohomology.map p (TrivialCupSanity.resTrivial p) n (π _ n v) = π _ n pv :=
    ConcreteCategory.congr_hom (π_map p (TrivialCupSanity.resTrivial p) n) v
  have hpvx : ∀ y, iCocycles _ n pv y = iCocycles _ n v (p ∘ y) := fun y =>
    congrFun (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (cochainsMap p (TrivialCupSanity.resTrivial p)) n) v) y
  obtain ⟨t, ht⟩ := exists_cast_cocycle (add_comm 2 n) (cocycleMul z pv)
  obtain ⟨w, hw⟩ := exists_cocycle_pullCochain p (hT.transferHom_comm n) t
  have hc : π (Rep.trivial ℚ G ℚ) n w = r • π _ n v := by
    refine π_pullCochain_cap (p := p) hT.transferHom_comm z _ (fun y => ?_) v w ?_
    · rw [pullCochain_transferHom, ← hzv, Subsingleton.elim y ![]]
    · rw [hw]
      congr 1
      funext y
      rw [ht, TrivialCupSanity.cocycleMul_apply, hpvx]
      congr 1
      · refine congrArg _ (funext fun j => ?_)
        fin_cases j <;> rfl
      · refine congrArg _ (funext fun j => congrArg p (congrArg y (Fin.ext ?_)))
        show 2 + (j : ℕ) = _
        simp only [Fin.val_succ]
        omega
  refine ⟨hT, t, w, ?_, hc, fun y => ?_⟩
  · rw [hpv, trivialCup_graded_comm, Even.neg_one_pow (Even.mul_left even_two n), one_smul,
      TrivialCupSanity.trivialCup_π z pv (cocycleMul z pv) (TrivialCupSanity.cocycleMul_apply z pv)]
    exact (TrivialCupSanity.castDegree_π _ _ t ht).symm
  · rw [hw, pullCochain_transferHom]

/-- **The transfer of a kappa class integrates along the fibres in every degree**: on the universal
bundle it sends `p^* b ∪ ev` to `(2 - 2g) b` for every class `b` of the mapping class group, as
pushing forward does, so neither a sign in higher degrees nor another factor is possible. -/
theorem kappa_projection_formula {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {g i : ℕ} {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
    {Sg : Surface.ClosedOriented S' g} {x : S'}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod Sg.orientation ({x} : Set S')}
    {κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)}
    (h : IsKappaClassOfBundle o Sg x cap i κ) :
    ∃ ev T, IsVerticalEulerClass o Sg.orientation x cap ev ∧
      IsFibreIntegral (bundleProj o Sg.orientation x cap) T (cupPow ev i) κ ∧
      ∀ (n : ℕ) (b : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) n),
        IsTransferIntegral (bundleProj o Sg.orientation x cap) T
          (trivialCup n 2 (groupCohomology.map (bundleProj o Sg.orientation x cap)
            (TrivialCupSanity.resTrivial _) n b) ev) ((2 - 2 * (g : ℚ)) • b) := by
  obtain ⟨e, -, -, -, ev, hev, r, ⟨-, rfl⟩, T, hv, hint⟩ := h
  exact ⟨ev, T, hev, hint, fun _ b => isTransferIntegral_projection hint.2.2.1 hv b⟩

end OneBoundary

section Empty

/-- The empty open part of the torus. -/
abbrev EmptyPart : Type := (⊥ : TopologicalSpace.Opens (Circle × Circle))

instance : IsEmpty EmptyPart := ⟨fun p => p.2⟩

/-- Its orientation. -/
def emptyOrientation : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) EmptyPart :=
  ⟨isEmptyElim, isEmptyElim⟩

/-- The empty surface has no classes: nothing caps it to a closed surface. -/
theorem not_isKappaClass_empty (g i : ℕ)
    (κ : groupCohomology (Rep.trivial ℚ (Surface.Mod emptyOrientation (∅ : Set EmptyPart)) ℚ)
      (2 * i)) :
    ¬ IsKappaClass emptyOrientation g i κ :=
  not_isKappaClass_of_boundaryless κ

/-- Capping the empty surface is trivial and its bundle is all of the fibre, but it has no
classes. -/
theorem not_isKappaClassOfBundle_empty (Sg : Surface.ClosedOriented (Surface.standard 2) 2)
    (x : Surface.standard 2) (i : ℕ)
    (κ : groupCohomology (Rep.trivial ℚ (Surface.Mod emptyOrientation (∅ : Set EmptyPart)) ℚ)
      (2 * i)) :
    ¬ IsKappaClassOfBundle emptyOrientation Sg x
      (1 : Surface.Mod emptyOrientation (∅ : Set EmptyPart) →*
        Surface.Mod Sg.orientation ({x} : Set (Surface.standard 2))) i κ := by
  rintro ⟨e, -, -, -, ev, ⟨-, t, -, ⟨a, f, -, -, -, hbd, -⟩, -⟩, -⟩
  exact isEmptyElim (a ((1 : Circle), (⊥ : Set.Icc (0 : ℝ) 1)))

end Empty

end

end StableMappingClass.KappaSanity
