import Canon.RepresentationTheory.GeometricLanglands.Relative.SphericalVariety.Little
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Prime
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

noncomputable section

open Polynomial SphericalVariety
open scoped Pointwise TensorProduct

namespace SphericalVariety.LittleSanity

section Spherical

open OnePoint

variable (K : Type) [Field K] [DecidableEq K]

/-- The Zariski topology on `ℙ¹(K)`: the cofinite topology. -/
instance projectiveLineTopology : TopologicalSpace (OnePoint K) := TopologicalSpace.cofinite

omit [Field K] [DecidableEq K] in
lemma isOpen_iff' {s : Set (OnePoint K)} : IsOpen s ↔ (s.Nonempty → sᶜ.Finite) := Iff.rfl

instance projectiveLineInfinite [Infinite K] : Infinite (OnePoint K) :=
  inferInstanceAs (Infinite (Option K))

instance projectiveLineIrreducible [Infinite K] : IrreducibleSpace (OnePoint K) where
  isPreirreducible_univ u v hu hv hu' hv' := by
    rw [Set.univ_inter] at hu' hv' ⊢
    simpa only [Set.compl_union, compl_compl] using
      (((isOpen_iff' K).1 hu hu').union ((isOpen_iff' K).1 hv hv')).infinite_compl.nonempty
  toNonempty := ⟨∞⟩

/-- The Borel subgroup `B = Stab(∞)` of upper triangular matrices. -/
abbrev borel : Subgroup (GL (Fin 2) K) := MulAction.stabilizer (GL (Fin 2) K) (∞ : OnePoint K)

/-- The unipotent `[[1, a], [0, 1]]`. -/
def upper (a : K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, a; 0, 1] (by simp)

omit [DecidableEq K] in
lemma upper_apply (a : K) (i j : Fin 2) : upper K a i j = !![1, a; 0, 1] i j := rfl

lemma upper_mem_borel (a : K) : upper K a ∈ borel K :=
  MulAction.mem_stabilizer_iff.2 (OnePoint.smul_infty_eq_self_iff.2 (by simp [upper_apply]))

lemma upper_smul_zero (a : K) : upper K a • ((0 : K) : OnePoint K) = (a : OnePoint K) := by
  rw [OnePoint.smul_some_eq_ite]; simp [upper_apply]

lemma orbit_borel_zero :
    MulAction.orbit (borel K) ((0 : K) : OnePoint K) = {(∞ : OnePoint K)}ᶜ := by
  ext x
  rw [MulAction.mem_orbit_iff, Set.mem_compl_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩ h
    have hb : (b : GL (Fin 2) K) • (∞ : OnePoint K) = ∞ := b.2
    exact OnePoint.coe_ne_infty (0 : K) (smul_left_cancel (b : GL (Fin 2) K) (h.trans hb.symm))
  · intro hx
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe a => exact ⟨⟨upper K a, upper_mem_borel K a⟩, upper_smul_zero K a⟩

/-- The flag variety `ℙ¹ = GL₂/B` is spherical: `B` has the open orbit `𝔸¹ = ℙ¹ ∖ {∞}`.
Catalogue: rt-def-spherical-variety. -/
theorem isSpherical_projectiveLine [Infinite K] : IsSpherical (borel K) (OnePoint K) := by
  refine ⟨inferInstance, ((0 : K) : OnePoint K), ?_⟩
  rw [orbit_borel_zero]
  exact (isOpen_iff' K).2 fun _ => by rw [compl_compl]; exact Set.finite_singleton _

/-- `ℙ¹` is not spherical for the trivial subgroup, although `GL₂` is transitive: no point is open.
Catalogue: rt-def-spherical-variety. -/
theorem not_isSpherical_projectiveLine_bot [Infinite K] :
    ¬ IsSpherical (⊥ : Subgroup (GL (Fin 2) K)) (OnePoint K) := by
  rintro ⟨-, x, hx⟩
  have h : MulAction.orbit (⊥ : Subgroup (GL (Fin 2) K)) x = {x} := by
    ext y
    rw [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, rfl⟩
      rw [Subgroup.smul_def, Subgroup.mem_bot.1 b.2, one_smul]
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  rw [h] at hx
  have hfin := (Set.finite_singleton x).union ((isOpen_iff' K).1 hx ⟨x, rfl⟩)
  rw [Set.union_compl_self] at hfin
  exact Set.infinite_univ hfin

end Spherical

section Cartan

variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- If every element of `B` is unipotent (`B = U`), the abstract Cartan `B/U` is trivial.
Catalogue: rt-def-abstract-cartan-subgroup. -/
theorem abstractCartan_eq_one_of_unipotent (B : Subgroup (LinearMap.GeneralLinearGroup k V))
    (h : ∀ b ∈ B, IsNilpotent ((b : Module.End k V) - 1)) (x : AlgebraicGroup.AbstractCartan B) :
    x = 1 := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
  exact (QuotientGroup.eq_one_iff b).2 (Subgroup.subset_normalClosure (h b b.2))

/-- If `B` acts unipotently, `A_X` is trivial.
Catalogue: rt-con-universal-cartan-spherical-variety. -/
theorem universalCartan_eq_one_of_unipotent (B : Subgroup (LinearMap.GeneralLinearGroup k V))
    [MulAction B X] (x₀ : X) (h : ∀ b ∈ B, IsNilpotent ((b : Module.End k V) - 1))
    (x : UniversalCartan B x₀) : x = 1 := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
  exact (QuotientGroup.eq_one_iff b).2 (Subgroup.subset_normalClosure (Or.inl (h b b.2)))

/-- If `B` fixes `x₀` (an open `B`-orbit that is a point: `X` of rank zero), `A_X` is trivial.
Catalogue: rt-con-universal-cartan-spherical-variety. -/
theorem universalCartan_eq_one_of_fixed (B : Subgroup (LinearMap.GeneralLinearGroup k V))
    [MulAction B X] (x₀ : X) (h : ∀ b : B, b • x₀ = x₀) (x : UniversalCartan B x₀) : x = 1 := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
  exact (QuotientGroup.eq_one_iff b).2
    (Subgroup.subset_normalClosure (Or.inr (MulAction.mem_stabilizer_iff.2 (h b))))

variable (k)

/-- `𝔾_m = GL₁ = GL(k)`. -/
abbrev torus : Subgroup (LinearMap.GeneralLinearGroup k k) := ⊤

lemma eq_one_of_isNilpotent (t : LinearMap.GeneralLinearGroup k k)
    (h : IsNilpotent ((t : Module.End k k) - 1)) : t = 1 := by
  have e : (t : Module.End k k) - 1 = algebraMap k (Module.End k k) ((t : Module.End k k) 1 - 1) :=
    LinearMap.ext_ring (by simp)
  rw [e, IsNilpotent.map_iff (algebraMap k (Module.End k k)).injective] at h
  exact Units.ext (LinearMap.ext_ring (by simpa [sub_eq_zero] using h.eq_zero))

/-- The abstract Cartan of `G = B = 𝔾_m` is `𝔾_m`: `B → B/U` is injective.
Catalogue: rt-def-abstract-cartan-subgroup. -/
theorem abstractCartan_units_injective :
    Function.Injective (QuotientGroup.mk : torus k → AlgebraicGroup.AbstractCartan (torus k)) := by
  intro a b hab
  have hN := Subgroup.normalClosure_le_normal (N := (⊥ : Subgroup (torus k)))
    (s := {b : torus k |
      IsNilpotent (((b : LinearMap.GeneralLinearGroup k k) : Module.End k k) - 1)})
    fun s hs => Subgroup.mem_bot.2 (Subtype.ext (eq_one_of_isNilpotent k s hs))
  have h := hN (QuotientGroup.eq.1 hab)
  rwa [Subgroup.mem_bot, inv_mul_eq_one] at h

/-- The torus `𝔾_m` acting on itself (`x₀ = 1`, trivial stabiliser) has `A_X = 𝔾_m`.
Catalogue: rt-con-universal-cartan-spherical-variety. -/
theorem universalCartan_units_injective :
    Function.Injective
      (QuotientGroup.mk : torus k → UniversalCartan (torus k) (1 : torus k)) := by
  intro a b hab
  have hN := Subgroup.normalClosure_le_normal (N := (⊥ : Subgroup (torus k)))
    (s := {b : torus k |
      IsNilpotent (((b : LinearMap.GeneralLinearGroup k k) : Module.End k k) - 1)} ∪
      (MulAction.stabilizer (torus k) (1 : torus k) : Set (torus k))) (by
      rintro s (hs | hs)
      · exact Subgroup.mem_bot.2 (Subtype.ext (eq_one_of_isNilpotent k _ hs))
      · have h1 : s * 1 = 1 := MulAction.mem_stabilizer_iff.1 hs
        exact Subgroup.mem_bot.2 (by simpa using h1))
  have h := hN (QuotientGroup.eq.1 hab)
  rwa [Subgroup.mem_bot, inv_mul_eq_one] at h

end Cartan

section CartanGL2

variable (k : Type) [Field k] [DecidableEq k]

/-- The upper triangular Borel `B ≤ GL(k²) = GL₂(k)` (`B = Stab(∞)` on `ℙ¹`). -/
abbrev upperBorel : Subgroup (LinearMap.GeneralLinearGroup k (Fin 2 → k)) :=
  (borel k).comap Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom

variable {k}

/-- The matrix of `b ∈ GL(k²)`. -/
abbrev mat (b : LinearMap.GeneralLinearGroup k (Fin 2 → k)) : Matrix (Fin 2) (Fin 2) k :=
  (Matrix.GeneralLinearGroup.toLin.symm b : GL (Fin 2) k)

omit [DecidableEq k] in
lemma mat_mul (a b : LinearMap.GeneralLinearGroup k (Fin 2 → k)) : mat (a * b) = mat a * mat b := by
  rw [mat, map_mul, Units.val_mul]

lemma upperBorel_entry {b : LinearMap.GeneralLinearGroup k (Fin 2 → k)} (hb : b ∈ upperBorel k) :
    mat b 1 0 = 0 ∧ mat b 0 0 ≠ 0 ∧ mat b 1 1 ≠ 0 := by
  have h : mat b 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1 (MulAction.mem_stabilizer_iff.1 hb)
  have hd := (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.toLin.symm b)).ne_zero
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at hd
  change mat b 0 0 * mat b 1 1 - mat b 0 1 * mat b 1 0 ≠ 0 at hd
  rw [h, mul_zero, sub_zero] at hd
  exact ⟨h, left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩

omit [DecidableEq k] in
lemma upperTriangular_pow {N : Matrix (Fin 2) (Fin 2) k} (h : N 1 0 = 0) (n : ℕ) :
    (N ^ n) 1 0 = 0 ∧ (N ^ n) 0 0 = N 0 0 ^ n ∧ (N ^ n) 1 1 = N 1 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, h, h1, h2, h3]

omit [DecidableEq k] in
lemma end_sub_one (b : LinearMap.GeneralLinearGroup k (Fin 2 → k)) :
    (b : Module.End k (Fin 2 → k)) - 1 = Matrix.toLinAlgEquiv' (mat b - 1) := by
  rw [map_sub, map_one]
  congr 1
  conv_lhs => rw [← Matrix.GeneralLinearGroup.toLin.apply_symm_apply b]
  rw [Matrix.GeneralLinearGroup.coe_toLin]
  rfl

lemma isNilpotent_iff {b : LinearMap.GeneralLinearGroup k (Fin 2 → k)} (hb : b ∈ upperBorel k) :
    IsNilpotent ((b : Module.End k (Fin 2 → k)) - 1) ↔ mat b 0 0 = 1 ∧ mat b 1 1 = 1 := by
  obtain ⟨h10, -, -⟩ := upperBorel_entry hb
  rw [end_sub_one, IsNilpotent.map_iff Matrix.toLinAlgEquiv'.injective]
  have hN : (mat b - 1) 1 0 = 0 := by simp [h10]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨-, h0, h1⟩ := upperTriangular_pow hN n
    rw [hn] at h0 h1
    have e0 : (mat b - 1) 0 0 = 0 := IsNilpotent.eq_zero ⟨n, h0.symm.trans rfl⟩
    have e1 : (mat b - 1) 1 1 = 0 := IsNilpotent.eq_zero ⟨n, h1.symm.trans rfl⟩
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at e0 e1
    exact ⟨e0, e1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, h0, h1, h10]

variable (k)

/-- The diagonal `B → (kˣ)²` of the upper triangular Borel. -/
def diagHom : upperBorel k →* kˣ × kˣ where
  toFun b := (Units.mk0 _ (upperBorel_entry b.2).2.1, Units.mk0 _ (upperBorel_entry b.2).2.2)
  map_one' := by ext <;> simp [mat]
  map_mul' a b := by
    have ha := (upperBorel_entry a.2).1
    have hb := (upperBorel_entry b.2).1
    ext <;> simp [mat_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

lemma diagHom_ker :
    (diagHom k).ker = Subgroup.normalClosure
      {b : upperBorel k |
        IsNilpotent (((b : LinearMap.GeneralLinearGroup k (Fin 2 → k)) :
          Module.End k (Fin 2 → k)) - 1)} := by
  refine le_antisymm (fun b hb => Subgroup.subset_normalClosure ?_)
    (Subgroup.normalClosure_le_normal fun b hb => ?_)
  · have h := congrArg (fun x : kˣ × kˣ => ((x.1 : k), (x.2 : k))) ((diagHom k).mem_ker.1 hb)
    simp only [diagHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Prod.fst_one,
      Prod.snd_one, Units.val_one, Prod.mk.injEq] at h
    exact (isNilpotent_iff b.2).2 h
  · obtain ⟨h0, h1⟩ := (isNilpotent_iff b.2).1 hb
    change b ∈ (diagHom k).ker
    rw [MonoidHom.mem_ker]
    ext <;> simp [diagHom, h0, h1]

lemma diagHom_surjective : Function.Surjective (diagHom k) := by
  rintro ⟨s, t⟩
  let g : GL (Fin 2) k := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(s : k), 0; 0, (t : k)]
    (by simp [Matrix.det_fin_two])
  have hg : Matrix.GeneralLinearGroup.toLin g ∈ upperBorel k := by
    change Matrix.GeneralLinearGroup.toLin.symm (Matrix.GeneralLinearGroup.toLin g) ∈ borel k
    rw [MulEquiv.symm_apply_apply]
    exact MulAction.mem_stabilizer_iff.2 (OnePoint.smul_infty_eq_self_iff.2 rfl)
  refine ⟨⟨_, hg⟩, ?_⟩
  ext <;> simp [diagHom, mat, g, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- The abstract Cartan of the upper triangular Borel of `GL₂` is `(kˣ)²`, by the diagonal.
Catalogue: rt-def-abstract-cartan-subgroup. -/
theorem abstractCartan_upperBorel :
    ∃ e : AlgebraicGroup.AbstractCartan (upperBorel k) ≃* kˣ × kˣ,
      ∀ b : upperBorel k, e (QuotientGroup.mk b) = diagHom k b :=
  ⟨(QuotientGroup.quotientMulEquivOfEq (diagHom_ker k).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (diagHom_surjective k)), fun _ => rfl⟩

end CartanGL2

section Colors

variable (k : Type) [Field k]

/-- `B = Stab({0}) ⊆ Aut_k(k[x])`. -/
abbrev stabZero : Subgroup (k[X] ≃ₐ[k] k[X]) :=
  MulAction.stabilizer (k[X] ≃ₐ[k] k[X]) (Ideal.span {X} : Ideal k[X])

lemma spanX_isPrime : (Ideal.span {X} : Ideal k[X]).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).2 prime_X

lemma spanX_height : (Ideal.span {X} : Ideal k[X]).height = 1 := by
  have := spanX_isPrime k
  refine le_antisymm ?_ (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero X_ne_zero))
  exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {X}) (Ideal.span {X})
    (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; exact Set.mem_singleton _)

lemma translate_smul_spanX :
    algEquivAevalXAddC (1 : k) • (Ideal.span {X} : Ideal k[X]) = Ideal.span {X + C 1} := by
  rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]
  congr 2
  change algEquivAevalXAddC (1 : k) X = X + C 1
  rw [algEquivAevalXAddC_apply, aeval_X]

lemma spanXAddOne_ne : (Ideal.span {X + C 1} : Ideal k[X]) ≠ Ideal.span {X} := by
  intro h
  have hX : (X : k[X]) ∈ Ideal.span {X + C 1} := by rw [h]; exact Ideal.mem_span_singleton_self X
  rw [Ideal.mem_span_singleton] at hX
  have := eval_dvd (x := -1) hX
  simp at this

/-- The divisor `{0}` of `𝔸¹` is a color for `G = Aut(k[x])`, `B = Stab({0})`: it is `B`-stable
and moved by the translation `x ↦ x + 1`.
Catalogue: rt-def-color. -/
theorem spanX_mem_colors : (Ideal.span {X} : Ideal k[X]) ∈ colors _ k[X] (stabZero k) :=
  ⟨spanX_isPrime k, spanX_height k, fun _ hb => MulAction.mem_stabilizer_iff.1 hb,
    algEquivAevalXAddC 1, by rw [translate_smul_spanX]; exact spanXAddOne_ne k⟩

/-- With `B = G` there are no colors: every `B`-stable divisor is `G`-stable.
Catalogue: rt-def-color. -/
theorem colors_top {G A : Type*} [Group G] [CommRing A] [MulSemiringAction G A] :
    colors G A ⊤ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hB, g, hg⟩ => hg (hB g (Subgroup.mem_top g))

/-- The color `{0}` of `𝔸¹`. -/
def zeroColor : colors _ k[X] (stabZero k) := ⟨_, spanX_mem_colors k⟩

/-- `r({0}) = {α}` when `P_α = G = Aut(k[x])`: the translation moves `{0}`.
Catalogue: rt-con-diagram-colors-maps-r-v. -/
theorem colorRoots_top : colorRoots (fun _ : Unit => ⊤) (zeroColor k) = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨algEquivAevalXAddC 1, Subgroup.mem_top _, by
    change algEquivAevalXAddC (1 : k) • (Ideal.span {X} : Ideal k[X]) ≠ Ideal.span {X}
    rw [translate_smul_spanX]; exact spanXAddOne_ne k⟩

/-- `r(D) = ∅` when every `P_α` is `B`: `B` stabilises every color.
Catalogue: rt-con-diagram-colors-maps-r-v. -/
theorem colorRoots_borel {G A ι : Type*} [Group G] [CommRing A] [MulSemiringAction G A]
    (B : Subgroup G) (D : colors G A B) : colorRoots (fun _ : ι => B) D = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨g, hg, hne⟩ => hne (D.2.2.2.1 g hg)

end Colors

section GmGL

open MvPolynomial

variable (k : Type) [Field k]

/-- `ud - vc - 1` on `k[v, u, c, d]` (variables `0 = v`, `1 = u`, `2 = c`, `3 = d`). -/
abbrev relGm : MvPolynomial (Fin 4) k := X 1 * X 3 - X 0 * X 2 - 1

/-- The coordinate ring `k[u, v, c, d]/(ud - vc - 1)` of `𝔾_m\GL₂`, `u = a/det`, `v = b/det`. -/
abbrev GmGL : Type := MvPolynomial (Fin 4) k ⧸ Ideal.span {relGm k}

/-- The coordinate functions of `𝔾_m\GL₂`. -/
abbrev gen (i : Fin 4) : GmGL k := Ideal.Quotient.mk _ (X i)

lemma gen_rel : gen k 1 * gen k 3 - gen k 0 * gen k 2 - 1 = 0 := by
  have h := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (relGm k))
  simpa only [relGm, map_sub, map_mul, map_one] using h

variable {k}

/-- The entry `g i j`, in `k[𝔾_m\GL₂]`. -/
abbrev ent (g : GL (Fin 2) k) (i j : Fin 2) : GmGL k :=
  algebraMap k (GmGL k) ((g : Matrix (Fin 2) (Fin 2) k) i j)

/-- `det(g)⁻¹`, in `k[𝔾_m\GL₂]`. -/
abbrev detInv (g : GL (Fin 2) k) : GmGL k :=
  algebraMap k (GmGL k) (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k)

lemma detInv_mul_det (g : GL (Fin 2) k) :
    detInv g * (ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0) = 1 := by
  rw [detInv, ent, ent, ent, ent, ← map_mul, ← map_mul, ← map_sub, ← map_mul,
    ← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, Units.inv_mul, map_one]

/-- Right translation by `g` on the coordinates: `(a, b) ↦ (a, b) g`, `(c, d) ↦ (c, d) g`. -/
def transImg (g : GL (Fin 2) k) : Fin 4 → GmGL k :=
  ![detInv g * (gen k 1 * ent g 0 1 + gen k 0 * ent g 1 1),
    detInv g * (gen k 1 * ent g 0 0 + gen k 0 * ent g 1 0),
    gen k 2 * ent g 0 0 + gen k 3 * ent g 1 0,
    gen k 2 * ent g 0 1 + gen k 3 * ent g 1 1]

/-- Right translation by `g`, an algebra endomorphism of `k[𝔾_m\GL₂]`. -/
def trans (g : GL (Fin 2) k) : GmGL k →ₐ[k] GmGL k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (transImg g)) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    convert mul_zero _
    simp only [relGm, map_sub, map_mul, map_one, MvPolynomial.aeval_X, transImg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (detInv g * (ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0)) * gen_rel k +
      detInv_mul_det g

lemma trans_gen (g : GL (Fin 2) k) (i : Fin 4) : trans g (gen k i) = transImg g i := by
  exact MvPolynomial.aeval_X (transImg g) i

lemma trans_ext {f g : GmGL k →ₐ[k] GmGL k} (h : ∀ i, f (gen k i) = g (gen k i)) : f = g :=
  Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext h)

lemma trans_one : trans (1 : GL (Fin 2) k) = AlgHom.id k _ := by
  refine trans_ext fun i => ?_
  rw [trans_gen, AlgHom.id_apply]
  fin_cases i <;> simp [transImg, ent, detInv]

lemma trans_mul (g h : GL (Fin 2) k) : trans (g * h) = (trans g).comp (trans h) := by
  refine trans_ext fun i => ?_
  rw [AlgHom.comp_apply, trans_gen, trans_gen]
  have hd : detInv (g * h) = detInv g * detInv h := by
    rw [detInv, detInv, detInv, map_mul, mul_inv, Units.val_mul, map_mul]
  fin_cases i <;>
  · simp only [transImg, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, map_mul, map_add, AlgHom.commutes, trans_gen, hd, ent,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- `GL₂` acts on `k[𝔾_m\GL₂]` by right translation. -/
instance : MulSemiringAction (GL (Fin 2) k) (GmGL k) where
  smul g a := trans g a
  one_smul a := by change trans 1 a = a; rw [trans_one, AlgHom.id_apply]
  mul_smul g h a := by change trans (g * h) a = trans g (trans h a); rw [trans_mul]; rfl
  smul_zero g := map_zero (trans g)
  smul_add g := map_add (trans g)
  smul_one g := map_one (trans g)
  smul_mul g := map_mul (trans g)

lemma smul_gen (g : GL (Fin 2) k) (i : Fin 4) : g • gen k i = transImg g i := trans_gen g i

variable (k)

/-- `ud - vc - 1` is irreducible: linear in `v` with coprime coefficients `-c`, `ud - 1`. -/
lemma irreducible_relGm : Irreducible (relGm k) := by
  rw [← MulEquiv.irreducible_iff (finSuccEquiv k 3)]
  have e : finSuccEquiv k 3 (relGm k) =
      Polynomial.C (-X 1) * Polynomial.X + Polynomial.C (X 0 * X 2 - 1) := by
    have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
    have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
    have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
    rw [relGm, h1, h2, h3, map_sub, map_sub, map_mul, map_mul, finSuccEquiv_X_zero,
      finSuccEquiv_X_succ, finSuccEquiv_X_succ, finSuccEquiv_X_succ, map_one, map_neg, map_sub,
      map_mul, map_one]
    ring
  rw [e]
  refine Polynomial.irreducible_C_mul_X_add_C (neg_ne_zero.2 (MvPolynomial.X_ne_zero _)) ?_
  have hp : Irreducible (-X 1 : MvPolynomial (Fin 3) k) := (Prime.neg X_prime).irreducible
  refine hp.isRelPrime_iff_not_dvd.2 fun h => ?_
  have := map_dvd (MvPolynomial.eval (fun _ => (0 : k))) h
  simp at this

instance : IsDomain (GmGL k) :=
  (Ideal.Quotient.isDomain_iff_prime _).2 ((Ideal.span_singleton_prime
    (irreducible_relGm k).ne_zero).2 (irreducible_relGm k).prime)

/-- If `χ ∘ ψ` is the quotient map by `I ≤ ker ψ`, then `I = ker ψ`. -/
lemma ker_eq_of_comp {R L : Type*} [CommRing R] [CommRing L] (I : Ideal R) (ψ : R →+* L)
    (χ : L →+* R ⧸ I) (h : χ.comp ψ = Ideal.Quotient.mk I) (hI : I ≤ RingHom.ker ψ) :
    RingHom.ker ψ = I := by
  refine le_antisymm (fun f hf => ?_) hI
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← h, RingHom.comp_apply, (RingHom.mem_ker).1 hf, map_zero]

/-- `k[T, T⁻¹][Y]`. -/
abbrev Lau : Type := Polynomial (LaurentPolynomial k)

/-- `T^n ∈ k[T, T⁻¹] ⊆ k[T, T⁻¹][Y]`. -/
abbrev tt (n : ℤ) : Lau k := Polynomial.C (LaurentPolynomial.T n)

lemma tt_mul_tt : tt k 1 * tt k (-1) = 1 := by
  rw [tt, tt, ← Polynomial.C_mul, ← LaurentPolynomial.T_add]; simp

lemma tt_ne_zero (n : ℤ) : tt k n ≠ 0 :=
  (Polynomial.C_ne_zero).2 (LaurentPolynomial.isUnit_T n).ne_zero

/-- The images of `(v, u, c, d)` on the divisor `c = 0`: `(Y, T, 0, T⁻¹)`. -/
abbrev imgC : Fin 4 → Lau k := ![Polynomial.X, tt k 1, 0, tt k (-1)]

/-- The images of `(v, u, c, d)` on the divisor `u = 0`: `(-T⁻¹, 0, T, Y)`. -/
abbrev imgU : Fin 4 → Lau k := ![-tt k (-1), 0, tt k 1, Polynomial.X]

/-- `k[𝔾_m\GL₂] → k[𝔾_m\GL₂]/(c) ≅ k[T, T⁻¹][Y]`. -/
def psiC : GmGL k →ₐ[k] Lau k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (imgC k)) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    convert mul_zero _
    simp only [relGm, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, sub_zero, tt_mul_tt, sub_self]

/-- `k[𝔾_m\GL₂] → k[𝔾_m\GL₂]/(u) ≅ k[T, T⁻¹][Y]`. -/
def psiU : GmGL k →ₐ[k] Lau k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (imgU k)) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    convert mul_zero _
    simp only [relGm, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, zero_sub]
    linear_combination tt_mul_tt k

lemma psiC_gen (i : Fin 4) : psiC k (gen k i) = imgC k i := MvPolynomial.aeval_X (imgC k) i

lemma psiU_gen (i : Fin 4) : psiU k (gen k i) = imgU k i := MvPolynomial.aeval_X (imgU k) i

/-- A left inverse `k[T, T⁻¹][Y] → A/(x)`, `T ↦ t`, `Y ↦ y`, for a unit `t` of `A/(x)`. -/
def chi {A : Type*} [CommRing A] [Algebra k A] (t : Aˣ) (y : A) : Lau k →+* A :=
  Polynomial.eval₂RingHom (AddMonoidAlgebra.lift k A ℤ
    ((Units.coeHom A).comp (zpowersHom Aˣ t))).toRingHom y

lemma chi_C_T {A : Type*} [CommRing A] [Algebra k A] (t : Aˣ) (y : A) (n : ℤ) :
    chi k t y (tt k n) = ((t ^ n : Aˣ) : A) := by
  rw [chi, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  change AddMonoidAlgebra.lift k A ℤ _ (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

lemma chi_X {A : Type*} [CommRing A] [Algebra k A] (t : Aˣ) (y : A) :
    chi k t y Polynomial.X = y := by
  simp [chi]

lemma chi_algebraMap {A : Type*} [CommRing A] [Algebra k A] (t : Aˣ) (y : A) (r : k) :
    chi k t y (algebraMap k (Lau k) r) = algebraMap k A r := by
  rw [chi, Polynomial.coe_eval₂RingHom, Polynomial.algebraMap_apply, Polynomial.eval₂_C]
  exact AlgHom.commutes _ r

/-- `u` is a unit modulo `c`, with inverse `d`. -/
def uBar : (GmGL k ⧸ Ideal.span {gen k 2})ˣ where
  val := Ideal.Quotient.mk _ (gen k 1)
  inv := Ideal.Quotient.mk _ (gen k 3)
  val_inv := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton'.2 ⟨gen k 0, by linear_combination (-1 : GmGL k) * gen_rel k⟩
  inv_val := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton'.2 ⟨gen k 0, by linear_combination (-1 : GmGL k) * gen_rel k⟩

/-- `c` is a unit modulo `u`, with inverse `-v`. -/
def cBar : (GmGL k ⧸ Ideal.span {gen k 1})ˣ where
  val := Ideal.Quotient.mk _ (gen k 2)
  inv := Ideal.Quotient.mk _ (-gen k 0)
  val_inv := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton'.2 ⟨-gen k 3, by linear_combination -gen_rel k⟩
  inv_val := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton'.2 ⟨-gen k 3, by linear_combination -gen_rel k⟩

lemma chi_comp_algebraMap {I : Ideal (GmGL k)} (ψ : GmGL k →ₐ[k] Lau k) (t : (GmGL k ⧸ I)ˣ)
    (y : GmGL k ⧸ I) (r : k) :
    chi k t y (ψ (Ideal.Quotient.mk _ (MvPolynomial.C r))) =
      Ideal.Quotient.mk I (Ideal.Quotient.mk _ (MvPolynomial.C r)) := by
  change chi k t y (ψ (Ideal.Quotient.mk _ (algebraMap k _ r))) =
    Ideal.Quotient.mk I (Ideal.Quotient.mk _ (algebraMap k _ r))
  rw [Ideal.Quotient.mk_algebraMap, AlgHom.commutes, chi_algebraMap, Ideal.Quotient.mk_algebraMap]

lemma ker_psiC : RingHom.ker (psiC k) = Ideal.span {gen k 2} := by
  refine ker_eq_of_comp _ (psiC k : GmGL k →+* Lau k)
    (chi k (uBar k) (Ideal.Quotient.mk _ (gen k 0))) ?_ ?_
  · refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_))
    · simp only [RingHom.comp_apply]
      exact chi_comp_algebraMap k (psiC k) (uBar k) _ r
    · change chi k _ _ (psiC k (gen k i)) = Ideal.Quotient.mk _ (gen k i)
      rw [psiC_gen]
      fin_cases i
      · exact chi_X k _ _
      · change chi k _ _ (tt k 1) = _
        rw [chi_C_T, zpow_one]; rfl
      · change chi k _ _ 0 = _
        rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      · change chi k _ _ (tt k (-1)) = _
        rw [chi_C_T, zpow_neg_one]; rfl
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact psiC_gen k 2

lemma ker_psiU : RingHom.ker (psiU k) = Ideal.span {gen k 1} := by
  refine ker_eq_of_comp _ (psiU k : GmGL k →+* Lau k)
    (chi k (cBar k) (Ideal.Quotient.mk _ (gen k 3))) ?_ ?_
  · refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_))
    · simp only [RingHom.comp_apply]
      exact chi_comp_algebraMap k (psiU k) (cBar k) _ r
    · change chi k _ _ (psiU k (gen k i)) = Ideal.Quotient.mk _ (gen k i)
      rw [psiU_gen]
      fin_cases i
      · change chi k _ _ (-tt k (-1)) = _
        rw [map_neg, chi_C_T, zpow_neg_one]
        change -Ideal.Quotient.mk _ (-gen k 0) = _
        rw [map_neg, neg_neg]; rfl
      · change chi k _ _ 0 = _
        rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      · change chi k _ _ (tt k 1) = _
        rw [chi_C_T, zpow_one]; rfl
      · exact chi_X k _ _
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact psiU_gen k 1

lemma isPrime_of_ker {x : GmGL k} {ψ : GmGL k →ₐ[k] Lau k} (h : RingHom.ker ψ = Ideal.span {x}) :
    (Ideal.span {x}).IsPrime :=
  h ▸ RingHom.ker_isPrime _

lemma height_of_ker {x : GmGL k} {ψ : GmGL k →ₐ[k] Lau k} (h : RingHom.ker ψ = Ideal.span {x})
    (hx : x ≠ 0) : (Ideal.span {x}).height = 1 :=
  Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hx)
    fun hu => (isPrime_of_ker k h).ne_top (Ideal.span_singleton_eq_top.2 hu)

lemma gen_two_ne_zero : gen k 2 ≠ 0 := fun h =>
  tt_ne_zero k 1 ((psiU_gen k 2).symm.trans (by rw [h, map_zero]))

lemma gen_one_ne_zero : gen k 1 ≠ 0 := fun h =>
  tt_ne_zero k 1 ((psiC_gen k 1).symm.trans (by rw [h, map_zero]))

lemma smul_span (g : GL (Fin 2) k) (x : GmGL k) :
    g • (Ideal.span {x} : Ideal (GmGL k)) = Ideal.span {g • x} := by
  rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]; rfl

lemma smul_span_ne {g : GL (Fin 2) k} {x : GmGL k} {ψ : GmGL k →ₐ[k] Lau k}
    (h : RingHom.ker ψ = Ideal.span {x}) (hg : ψ (g • x) ≠ 0) :
    g • (Ideal.span {x} : Ideal (GmGL k)) ≠ Ideal.span {x} := by
  rw [smul_span]
  intro h'
  have hm : g • x ∈ Ideal.span {x} := h' ▸ Ideal.mem_span_singleton_self _
  rw [← h, RingHom.mem_ker] at hm
  exact hg hm

/-- The Weyl element `[[0, 1], [1, 0]]`. -/
def swapGL : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])

lemma swapGL_apply (i j : Fin 2) :
    (swapGL k : Matrix (Fin 2) (Fin 2) k) i j = !![0, 1; 1, 0] i j := rfl

variable [DecidableEq k]

lemma borel_entry {b : GL (Fin 2) k} (hb : b ∈ borel k) :
    (b : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧ (b : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := by
  have h := OnePoint.smul_infty_eq_self_iff.1 (MulAction.mem_stabilizer_iff.1 hb)
  refine ⟨h, fun h0 => (Matrix.GeneralLinearGroup.det b).ne_zero ?_⟩
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h, h0]; ring

/-- Example 4.3.9 (`𝔾_m\GL₂`): the divisors `c = 0` and `a = 0` (`u = a/det`) are colors for the
upper triangular Borel `B = Stab(∞)`, `GL₂` acting by right translation.
Catalogue: rt-def-color. -/
theorem gmGL_colors :
    Ideal.span {gen k 2} ∈ colors (GL (Fin 2) k) (GmGL k) (borel k) ∧
      Ideal.span {gen k 1} ∈ colors (GL (Fin 2) k) (GmGL k) (borel k) := by
  refine ⟨⟨isPrime_of_ker k (ker_psiC k), height_of_ker k (ker_psiC k) (gen_two_ne_zero k),
    fun b hb => ?_, swapGL k, smul_span_ne k (ker_psiC k) ?_⟩,
    ⟨isPrime_of_ker k (ker_psiU k), height_of_ker k (ker_psiU k) (gen_one_ne_zero k),
    fun b hb => ?_, swapGL k, smul_span_ne k (ker_psiU k) ?_⟩⟩
  · obtain ⟨h10, h00⟩ := borel_entry k hb
    rw [smul_span, smul_gen]
    simp only [transImg, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ent, h10,
      map_zero, mul_zero, add_zero]
    exact Ideal.span_singleton_mul_right_unit ((Ne.isUnit h00).map _) _
  · rw [smul_gen]
    simp [transImg, ent, swapGL_apply, psiC_gen, (LaurentPolynomial.isUnit_T _).ne_zero]
  · obtain ⟨h10, h00⟩ := borel_entry k hb
    rw [smul_span, smul_gen]
    simp only [transImg, Matrix.cons_val_one, ent, h10, map_zero, mul_zero, add_zero]
    have e : detInv b * (gen k 1 * ent b 0 0) = gen k 1 * (detInv b * ent b 0 0) := by ring
    rw [e]
    exact Ideal.span_singleton_mul_right_unit (IsUnit.mul
      (IsUnit.map (algebraMap k (GmGL k)) (Units.isUnit (Matrix.GeneralLinearGroup.det b)⁻¹))
      (IsUnit.map (algebraMap k (GmGL k)) (Ne.isUnit h00))) _
  · rw [smul_gen]
    simp [transImg, ent, swapGL_apply, psiU_gen, (LaurentPolynomial.isUnit_T _).ne_zero,
      Matrix.det_fin_two]

end GmGL

section Cocharacter

variable (k : Type) [Field k]

/-- The trivial group, as a group of `k`-automorphisms of `k(x)`. -/
abbrev TrivialGroup : Type := ↥(⊥ : Subgroup (RatFunc k ≃ₐ[k] RatFunc k))

lemma smul_trivial (g : TrivialGroup k) (f : RatFunc k) : g • f = f := by
  rw [Subgroup.smul_def, Subgroup.mem_bot.mp g.2, one_smul]

/-- The coordinate `x`, a `B`-eigenfunction. -/
def xEigen : eigenfunctions k (RatFunc k) (⊤ : Subgroup (TrivialGroup k)) :=
  ⟨Units.mk0 RatFunc.X RatFunc.X_ne_zero, ⟨1, fun b => by simp [smul_trivial]⟩⟩

/-- The `x`-adic valuation of `k(x)`. -/
abbrev valX : Valuation (RatFunc k) (WithZero (Multiplicative ℤ)) :=
  (idealX k).valuation (RatFunc k)

lemma isPrimeDivisorValuation_valX : IsPrimeDivisorValuation k[X] (valX k) := by
  have := (idealX k).isPrime
  refine ⟨(idealX k).valuation_surjective (RatFunc k),
    fun r => (idealX k).valuation_le_one (K := RatFunc k) r, (idealX k).asIdeal, (idealX k).isPrime,
    ?_, fun r => (idealX k).valuation_lt_one_iff_mem (K := RatFunc k) r⟩
  rw [idealX_span]; exact spanX_height k

/-- `v_X` restricted to the units, as a hom to `Multiplicative ℤ`. -/
abbrev valXUnits : (RatFunc k)ˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map ((valX k : RatFunc k →* WithZero (Multiplicative ℤ))))

variable {G : Type*} [Group G] [MulSemiringAction G (RatFunc k)]

lemma valXUnits_const (B : Subgroup G) :
    (Units.map (algebraMap k (RatFunc k) : k →* RatFunc k)).range.subgroupOf
      (eigenfunctions k (RatFunc k) B) ≤
    ((valXUnits k).comp (eigenfunctions k (RatFunc k) B).subtype).ker := by
  rintro ⟨f, hf⟩ ⟨u, hu⟩
  simp only [Subgroup.coe_subtype] at hu
  subst hu
  have key : valX k (algebraMap k (RatFunc k) (u : k)) = 1 := by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
      IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem, idealX_span,
      Ideal.mem_span_singleton, X_dvd_iff, coeff_C_zero]
    exact u.ne_zero
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulEquiv.map_eq_one_iff, ← Units.val_eq_one,
    Units.coe_map]
  exact key

/-- The order of vanishing at `0`, as an element of `X_*(A_X)`. -/
def ordX (B : Subgroup G) : CocharacterLattice k (RatFunc k) B :=
  -MonoidHom.toAdditiveLeft (QuotientGroup.lift _ _ (valXUnits_const k B))

lemma isDivisorCocharacter_ordX (B : Subgroup G) :
    IsDivisorCocharacter k (RatFunc k) B (Ideal.span {X} : Ideal k[X]) (ordX k B) := by
  refine ⟨valX k, isPrimeDivisorValuation_valX k,
    fun r => by rw [← idealX_span]; exact (idealX k).valuation_lt_one_iff_mem (K := RatFunc k) r,
    fun f => ?_⟩
  change _ = WithZero.exp (-(-Multiplicative.toAdd (valXUnits k f)))
  rw [neg_neg, WithZero.exp]
  simp only [ofAdd_toAdd, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, WithZero.coe_unitsWithZeroEquiv_eq_units_val, Units.coe_map]

/-- The divisor `{0}` of `𝔸¹` has a cocharacter `v̌` with value `1` on the coordinate `x`: the
order of vanishing along `{0}` (positive on the equation of the divisor).
Catalogue: rt-con-diagram-colors-maps-r-v. -/
theorem isDivisorCocharacter_spanX :
    ∃ φ, IsDivisorCocharacter k (RatFunc k) (⊤ : Subgroup (TrivialGroup k))
      (Ideal.span {X} : Ideal k[X]) φ ∧ φ (Additive.ofMul ↑(xEigen k)) = 1 := by
  have hx : ((valXUnits k (xEigen k) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (-1) := by
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, WithZero.coe_unitsWithZeroEquiv_eq_units_val, Units.coe_map]
    exact valuation_X_eq_neg_one k
  refine ⟨ordX k ⊤, isDivisorCocharacter_ordX k ⊤, ?_⟩
  change -Multiplicative.toAdd (valXUnits k (xEigen k)) = 1
  rw [WithZero.coe_injective hx]
  rfl

/-- The cocharacter of the divisor `{0}` is not `0`: its valuation is `< 1` on `x ∈ (x)`.
Catalogue: rt-con-diagram-colors-maps-r-v. -/
theorem not_isDivisorCocharacter_spanX_zero :
    ¬ IsDivisorCocharacter k (RatFunc k) (⊤ : Subgroup (TrivialGroup k))
      (Ideal.span {X} : Ideal k[X]) 0 := by
  rintro ⟨v, -, hc, hv⟩
  have h1 := (hc X).2 (Ideal.mem_span_singleton_self X)
  rw [RatFunc.algebraMap_X] at h1
  have h2 := hv (xEigen k)
  simp only [AddMonoidHom.zero_apply, neg_zero, WithZero.exp_zero] at h2
  change v RatFunc.X = 1 at h2
  rw [h2] at h1
  exact lt_irrefl _ h1

/-- A prime-divisor valuation of `k(x)` of centre `p = (q)` is `exp(-1)^{ord_q}` on `k[x]`. -/
lemma valuation_polynomial {k : Type} [Field k] (p : Ideal k[X])
    (v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ)))
    (hv : IsPrimeDivisorValuation k[X] v)
    (hc : ∀ a : k[X], v (algebraMap k[X] (RatFunc k) a) < 1 ↔ a ∈ p) :
    ∃ q : k[X], Prime q ∧ p = Ideal.span {q} ∧ ∀ a : k[X], a ≠ 0 →
      v (algebraMap k[X] (RatFunc k) a) = WithZero.exp (-1) ^ multiplicity q a := by
  obtain ⟨hsurj, hle, p', hp', hh, hc'⟩ := hv
  have hpp : p = p' := Ideal.ext fun a => (hc a).symm.trans (hc' a)
  subst hpp
  have hbot : p ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hh
  set q := Submodule.IsPrincipal.generator p
  have hq : Prime q := Submodule.IsPrincipal.prime_generator_of_isPrime p hbot
  have hpq : p = Ideal.span {q} := (Ideal.span_singleton_generator p).symm
  have hunit : ∀ r : k[X], ¬ q ∣ r → v (algebraMap k[X] (RatFunc k) r) = 1 := fun r hr =>
    le_antisymm (hle r) (not_lt.1 fun h => hr (by
      rw [hc, hpq, Ideal.mem_span_singleton] at h; exact h))
  have hpow : ∀ a : k[X], a ≠ 0 →
      v (algebraMap k[X] (RatFunc k) a) = v (algebraMap k[X] (RatFunc k) q) ^ multiplicity q a := by
    intro a ha
    obtain ⟨r, hr, hnd⟩ := (FiniteMultiplicity.of_prime_left hq ha).exists_eq_pow_mul_and_not_dvd
    conv_lhs => rw [hr]
    rw [map_mul, map_pow, map_mul, map_pow, hunit r hnd, mul_one]
  have hq0 : v (algebraMap k[X] (RatFunc k) q) ≠ 0 := by
    rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))]
    exact hq.ne_zero
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v (algebraMap k[X] (RatFunc k) q) = WithZero.exp m :=
    ⟨_, (WithZero.exp_log hq0).symm⟩
  have hm0 : m < 0 := by
    have h : v (algebraMap k[X] (RatFunc k) q) < 1 :=
      (hc q).2 (hpq ▸ Ideal.mem_span_singleton_self q)
    rwa [hm, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  obtain ⟨f, hf⟩ := hsurj (WithZero.exp (-1))
  have hnum : f.num ≠ 0 := fun h0 => by
    rw [← RatFunc.num_div_denom f, h0, map_zero, zero_div, map_zero] at hf
    exact WithZero.zero_ne_coe hf
  rw [← RatFunc.num_div_denom f, map_div₀, hpow _ hnum, hpow _ f.denom_ne_zero, hm,
    ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_inj] at hf
  have h1 : m * ((multiplicity q f.num : ℤ) - multiplicity q f.denom) = -1 := by
    rw [← hf, mul_sub, nsmul_eq_mul, nsmul_eq_mul, mul_comm m, mul_comm m]
  have hm1 : m = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one h1 with h | h
    · omega
    · exact h
  exact ⟨q, hq, hpq, fun a ha => by rw [hpow a ha, hm, hm1]⟩

/-- Two prime-divisor valuations of `k(x)` with the same centre on `k[x]` are equal. -/
lemma valuation_unique {k : Type} [Field k] (p : Ideal k[X])
    (v w : Valuation (RatFunc k) (WithZero (Multiplicative ℤ)))
    (hv : IsPrimeDivisorValuation k[X] v)
    (hvc : ∀ a : k[X], v (algebraMap k[X] (RatFunc k) a) < 1 ↔ a ∈ p)
    (hw : IsPrimeDivisorValuation k[X] w)
    (hwc : ∀ a : k[X], w (algebraMap k[X] (RatFunc k) a) < 1 ↔ a ∈ p) : v = w := by
  obtain ⟨q, hq, hpq, hvq⟩ := valuation_polynomial p v hv hvc
  obtain ⟨q', hq', hpq', hwq⟩ := valuation_polynomial p w hw hwc
  have hpol : ∀ a : k[X],
      v (algebraMap k[X] (RatFunc k) a) = w (algebraMap k[X] (RatFunc k) a) := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero, map_zero, map_zero]
    · rw [hvq a ha, hwq a ha]
      have hass : Associated q q' := by
        rw [hpq, Ideal.span_singleton_eq_span_singleton] at hpq'; exact hpq'
      rw [multiplicity_eq_of_associated_left hass]
  ext f
  rw [← RatFunc.num_div_denom f, map_div₀, map_div₀, hpol, hpol]

/-- The graph of `v̌` is functional on `k[x]`: a prime divisor of `𝔸¹` has one cocharacter.
Catalogue: rt-con-diagram-colors-maps-r-v. -/
theorem isDivisorCocharacter_functional (B : Subgroup G) (p : Ideal k[X])
    (φ ψ : CocharacterLattice k (RatFunc k) B) (hφ : IsDivisorCocharacter k (RatFunc k) B p φ)
    (hψ : IsDivisorCocharacter k (RatFunc k) B p ψ) : φ = ψ := by
  obtain ⟨v, hv, hvc, hvφ⟩ := hφ
  obtain ⟨w, hw, hwc, hwψ⟩ := hψ
  have hvw := valuation_unique p v w hv hvc hw hwc
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
  have hx : x = Additive.ofMul (f : WeightLattice k (RatFunc k) B) := by rw [hf]; rfl
  subst hx
  have h := (hvφ f).symm.trans
    ((congrArg (fun u => u ((f : (RatFunc k)ˣ) : RatFunc k)) hvw).trans (hwψ f))
  exact neg_injective (WithZero.exp_inj.1 h)

/-- `Aut_k(k[x])` acting on `k(x)` by extension of automorphisms, compatibly with `k[x] ⊆ k(x)`. -/
instance autRatFunc : MulSemiringAction (k[X] ≃ₐ[k] k[X]) (RatFunc k) :=
  MulSemiringAction.compHom (RatFunc k) (IsFractionRing.fieldEquivOfAlgEquivHom k (RatFunc k))

/-- The cocharacter `v̌` chosen for the color `{0}` of `𝔸¹` (`G = Aut(k[x])` on `k[x]` and `k(x)`,
`B = Stab({0})`) is the order of vanishing `ord_0`.
Catalogue: rt-con-diagram-colors-maps-r-v. -/
theorem colorCocharacter_zeroColor :
    colorCocharacter k (RatFunc k) (zeroColor k) = ordX k (stabZero k) :=
  isDivisorCocharacter_functional k _ _ _ _
    (Classical.epsilon_spec ⟨_, isDivisorCocharacter_ordX k (stabZero k)⟩)
    (isDivisorCocharacter_ordX k (stabZero k))

end Cocharacter

section LogDifferential

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- `d log f` paired with a derivation `∂` is Mathlib's `Differential.logDeriv f = ∂f / f`.
Catalogue: rt-con-g-equivariant-map-x-t-x-borel-eigenfunctions. -/
theorem logDifferential_agrees (D : Derivation k K K) (f : Kˣ) :
    letI : Differential K := ⟨D.restrictScalars ℤ⟩
    D.liftKaehlerDifferential (Multiplicative.toAdd (logDifferential k K f)) =
      Differential.logDeriv (f : K) := by
  change D.liftKaehlerDifferential (((f⁻¹ : Kˣ) : K) • KaehlerDifferential.D k K f) = D f / f
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul,
    Units.val_inv_eq_inv_val, div_eq_inv_mul]

/-- `d log c = 0` for a constant `c ∈ kˣ`.
Catalogue: rt-con-g-equivariant-map-x-t-x-borel-eigenfunctions. -/
theorem logDifferential_algebraMap (c : kˣ) :
    logDifferential k K (Units.map (algebraMap k K : k →* K) c) = 1 := by
  change Multiplicative.ofAdd (_ • KaehlerDifferential.D k K (algebraMap k K c)) = 1
  rw [Derivation.map_algebraMap, smul_zero, ofAdd_zero]

/-- On `a*_X = k ⊗ X^*(A_X)`, paired with `∂`: `c ⊗ χ ↦ c ∂f_χ / f_χ`.
Catalogue: rt-con-g-equivariant-map-x-t-x-borel-eigenfunctions. -/
theorem aStarLogDifferential_tmul {G : Type*} [Group G] [MulSemiringAction G K] (B : Subgroup G)
    (D : Derivation k K K) (c : k) (f : eigenfunctions k K B) :
    D.liftKaehlerDifferential (aStarLogDifferential k K B
      (c ⊗ₜ Additive.ofMul (QuotientGroup.mk f : WeightLattice k K B))) =
      c • (D ((f : Kˣ) : K) / ((f : Kˣ) : K)) := by
  rw [aStarLogDifferential, LinearMap.liftBaseChange_tmul, LinearMap.map_smul_of_tower]
  congr 1
  exact logDifferential_agrees k K D f

end LogDifferential

/-- Type `T` in rank one (`π(v) = v²`, `c* = a*/±1`): `-1 ∈ W_X`.
Catalogue: rt-def-little-weyl-group. -/
theorem neg_mem_littleWeylGroup_sq :
    LinearEquiv.neg ℚ ∈ littleWeylGroup ℚ (fun v : ℚ => v ^ 2) :=
  fun v => neg_sq v

/-- Type `T` in rank one: the scaling by `2` is not in `W_X`.
Catalogue: rt-def-little-weyl-group. -/
theorem smul_two_not_mem_littleWeylGroup_sq :
    LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero ∉ littleWeylGroup ℚ (fun v : ℚ => v ^ 2) := by
  intro h
  have := h 1
  norm_num [LinearEquiv.smulOfNeZero_apply] at this

/-- An injective `π : a*_X → c*_X` (no folding) gives `W_X = 1`.
Catalogue: rt-def-little-weyl-group. -/
theorem littleWeylGroup_eq_bot {k V C : Type*} [Field k] [AddCommGroup V] [Module k V]
    (π : V → C) (hπ : Function.Injective π) : littleWeylGroup k π = ⊥ := by
  ext w
  rw [Subgroup.mem_bot]
  exact ⟨fun h => LinearEquiv.ext fun v => hπ (h v), fun h => by rw [h]; exact Subgroup.one_mem _⟩

/-- `-x² ∉ 2 ℤ x²`. -/
lemma neg_sq_ne_two_smul (n : ℤ) : -(X : ℤ[X]) ^ 2 ≠ 2 • n • X ^ 2 := by
  intro h
  have := congrArg (evalRingHom (1 : ℤ)) h
  simp [nsmul_eq_mul] at this
  omega

/-- `𝔾_m` acting on `V = k²` with weights `±x` (`c₂ = -x²`, `H² = ℤx`) is anomaly free (`β = x`).
Catalogue: rt-def-anomaly-free-strongly-anomaly-free-symplectic-g-variety. -/
theorem isAnomalyFree_gm :
    SymplecticVariety.IsAnomalyFree (AddSubgroup.zmultiples (X : ℤ[X]))
      (AddSubgroup.zmultiples (X ^ 2)) (-X ^ 2) :=
  ⟨X, AddSubgroup.mem_zmultiples _, -X ^ 2, neg_mem (AddSubgroup.mem_zmultiples _),
    by rw [two_nsmul]; ring⟩

/-- `𝔾_m` acting on `V = k²` with weights `±x` is not strongly anomaly free: `c₂ = -x²` is odd.
Catalogue: rt-def-anomaly-free-strongly-anomaly-free-symplectic-g-variety. -/
theorem not_isStronglyAnomalyFree_gm :
    ¬ SymplecticVariety.IsStronglyAnomalyFree (AddSubgroup.zmultiples ((X : ℤ[X]) ^ 2))
      (-X ^ 2) := by
  rintro ⟨γ, hγ, h⟩
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hγ
  exact neg_sq_ne_two_smul n h

/-- `(Sp(V), V)`, `dim V = 2`, is not anomaly free: `H²(BSp) = 0` and `c₂ = -x²` is odd.
Catalogue: rt-def-anomaly-free-strongly-anomaly-free-symplectic-g-variety. -/
theorem not_isAnomalyFree_sp :
    ¬ SymplecticVariety.IsAnomalyFree (⊥ : AddSubgroup ℤ[X])
      (AddSubgroup.zmultiples (X ^ 2)) (-X ^ 2) := by
  rintro ⟨β, hβ, γ, hγ, h⟩
  rw [AddSubgroup.mem_bot] at hβ
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hγ
  rw [hβ, zero_pow two_ne_zero, zero_add] at h
  exact neg_sq_ne_two_smul n h

section Degree

variable (k : Type) [Field k]

/-- The uniformiser `t ∈ k((t))ˣ`. -/
def tUnit : (HahnSeries ℤ k)ˣ :=
  Units.mk0 (HahnSeries.single 1 1) (HahnSeries.single_ne_zero one_ne_zero)

/-- `deg t = 1` for `η = id : 𝔾_m → 𝔾_m`: `t` is declared to have valuation `1`.
Catalogue: rt-con-degree-map-deg-automorphic-shearing. -/
theorem degreeMap_id_t :
    Multiplicative.toAdd (GeometricLanglands.degreeMap (MonoidHom.id _) (tUnit k)) = 1 :=
  HahnSeries.order_single one_ne_zero

/-- Constant loops have degree `0`.
Catalogue: rt-con-degree-map-deg-automorphic-shearing. -/
theorem degreeMap_const (c : kˣ) :
    Multiplicative.toAdd (GeometricLanglands.degreeMap
      (Units.map (HahnSeries.C : k →+* HahnSeries ℤ k).toMonoidHom) c) = 0 :=
  HahnSeries.order_C

end Degree

end SphericalVariety.LittleSanity
