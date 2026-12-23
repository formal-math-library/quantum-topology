import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Published2.LocalCoefficients.Chains
import Canon.Published2.LocalCoefficients.Cochains

/-!
# Tests for singular cochains with local coefficients

The coboundary is dual to the boundary of chains, it is the usual one for a constant system, and
the cocycles of degree zero are the flat sections of the system.
-/

namespace Published2.LocalCoefficients.CochainTests

universe u v w

open CategoryTheory

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-! ### The cochain complex -/

/-- Property. The differential of the cochain complex is the coboundary. -/
theorem cochainComplex_d (n : ℕ) :
    (cochainComplex L).d n (n + 1) = ModuleCat.ofHom (coboundary L n) :=
  CochainComplex.of_d (fun n => ModuleCat.of R (Cochain L n))
    (fun n => ModuleCat.ofHom (coboundary L n)) n

/-- Property. The cochain complex has the cochains in each degree. -/
theorem cochainComplex_X (n : ℕ) : (cochainComplex L).X n = ModuleCat.of R (Cochain L n) :=
  rfl

/-- Value. The coboundary of a cochain on a simplex: the alternating sum of its values on the faces,
each transported to the vertex `0`. -/
theorem coboundary_apply (n : ℕ) (c : Cochain L n) (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    coboundary L n c σ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      transport L σ (simplexMap i.succAbove (stdSimplex.vertex 0)) (stdSimplex.vertex 0)
        (c (σ.comp (simplexMap i.succAbove))) := by
  rw [coboundary, LinearMap.sum_apply, Finset.sum_apply]
  rfl

/-! ### Constant coefficients -/

/-- Example. With coefficients in a constant system a cochain is a function on the singular
simplices, and its coboundary is the alternating sum of the values on the faces. -/
theorem coboundary_constant (A : ModuleCat.{w} R) (n : ℕ)
    (c : C(stdSimplex ℝ (Fin (n + 1)), X) → A) (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    coboundary (constant X A) n c σ =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c (σ.comp (simplexMap i.succAbove)) :=
  coboundary_apply (constant X A) n c σ

/-- Value. On a point with integral coefficients, the coboundary of the `1`-cochain `1` is `1`: it is
`1 - 1 + 1` on a `2`-simplex, which has three faces. -/
theorem coboundary_point :
    coboundary (constant Unit (ModuleCat.of ℤ ℤ)) 1 (fun _ => (1 : ℤ)) = fun _ => (1 : ℤ) := by
  funext σ
  exact (coboundary_constant (ModuleCat.of ℤ ℤ) 1 _ σ).trans (Fin.sum_univ_three _)

open scoped Simplicial in
/-- Property. With coefficients in a constant system the coboundary is that of the singular cochains
with values in a module, up to the sign `(-1) ^ n`. -/
theorem coboundary_constant_eq {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (X : TopCat.{u}) (n : ℕ) (c : C(stdSimplex ℝ (Fin (n + 1)), X) → M)
    (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    coboundary (constant X (ModuleCat.of R M)) n c (X.toSSetObjEquiv _ s) =
      (-1 : ℤ) ^ n • AlgebraicTopology.singularCochainCoboundary R M X n
        (fun s => c (X.toSSetObjEquiv _ s)) s := by
  have h : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  rw [AlgebraicTopology.singularCochainCoboundary, LinearMap.smul_apply, Pi.smul_apply, smul_smul, h,
    one_smul, LinearMap.sum_apply, Finset.sum_apply]
  exact coboundary_constant (ModuleCat.of R M) n c _

/-! ### Duality with chains -/

/-- An element of a fibre of the dual system, as a linear form on the fibre of the system. -/
def form {x : FundamentalGroupoid X} (φ : (dual L).obj x) : L.obj x →ₗ[R] R :=
  φ

open scoped Classical in
/-- The value on chains of a cochain with coefficients in the dual system. -/
noncomputable def value {n : ℕ} (c : Cochain (dual L) n) : Chain L n →ₗ[R] R :=
  DFinsupp.lsum R fun σ => form L (c σ)

open scoped Classical in
/-- The value of a cochain on one simplex with a coefficient. -/
theorem value_single {n : ℕ} (c : Cochain (dual L) n) (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (a : L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    value L c (DFinsupp.single σ a) = form L (c σ) a :=
  DFinsupp.lsum_single _ _ _ _

/-- Transport in the dual system is composition with the transport backwards. -/
theorem form_transport {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p q : stdSimplex ℝ (Fin (n + 1))) (φ : (dual L).obj ⟨σ p⟩) :
    form L (transport (dual L) σ p q φ) = form L φ ∘ₗ transport L σ q p := by
  rw [← map_eq_transport σ (segment p q)]
  have h : (L.map (Groupoid.inv (FundamentalGroupoid.fromPath
      (.mk ((segment p q).map σ.continuous))))).hom = transport L σ q p :=
    map_eq_transport σ (segment p q).symm
  rw [← h]
  rfl

/-- Property. The coboundary is dual to the boundary: the value of `δ c` on a chain is the value of
`c` on its boundary. -/
theorem value_coboundary (n : ℕ) (c : Cochain (dual L) n) :
    value L (coboundary (dual L) n c) = value L c ∘ₗ boundary L n := by
  classical
  refine DFinsupp.lhom_ext fun σ a => ?_
  have h : form L (coboundary (dual L) n c σ) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      form L (transport (dual L) σ (simplexMap i.succAbove (stdSimplex.vertex 0))
        (stdSimplex.vertex 0) (c (σ.comp (simplexMap i.succAbove)))) :=
    coboundary_apply (dual L) n c σ
  rw [value_single, h, LinearMap.comp_apply, boundary, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, along_single, value_single,
    form_transport]
  rfl

/-! ### Degree zero -/

/-- Value. The coboundary of a section `s` of the system, as a `0`-cochain, on a singular
`1`-simplex `σ`: the value of `s` at the end of `σ`, transported to the beginning, less the value of
`s` at the beginning. -/
theorem coboundary_section (s : ∀ x : X, L.obj ⟨x⟩) (σ : C(stdSimplex ℝ (Fin 2), X)) :
    coboundary L 0 (fun τ => s (τ (stdSimplex.vertex 0))) σ =
      transport L σ (stdSimplex.vertex 1) (stdSimplex.vertex 0) (s (σ (stdSimplex.vertex 1))) -
        s (σ (stdSimplex.vertex 0)) := by
  let f (p : stdSimplex ℝ (Fin 2)) : L.obj ⟨σ (stdSimplex.vertex 0)⟩ :=
    transport L σ p (stdSimplex.vertex 0) (s (σ p))
  have h0 : f (simplexMap (0 : Fin 2).succAbove (stdSimplex.vertex 0)) = f (stdSimplex.vertex 1) :=
    congrArg f (stdSimplex.map_vertex _ _)
  have h1 : f (simplexMap (1 : Fin 2).succAbove (stdSimplex.vertex 0)) = f (stdSimplex.vertex 0) :=
    congrArg f (stdSimplex.map_vertex _ _)
  have h2 : f (stdSimplex.vertex 0) = s (σ (stdSimplex.vertex 0)) :=
    LinearMap.congr_fun (transport_self (L := L) σ _) _
  rw [coboundary, LinearMap.sum_apply, Finset.sum_apply, Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • f _ + (-1 : ℤ) ^ 1 • f _ = f (stdSimplex.vertex 1) - _
  rw [h0, h1, h2, pow_zero, one_smul, pow_one, neg_smul, one_smul, sub_eq_add_neg]

/-- Value. A section of the system is a `0`-cocycle exactly when it is flat: every path carries its
value at the beginning to its value at the end. -/
theorem coboundary_section_eq_zero_iff (s : ∀ x : X, L.obj ⟨x⟩) :
    coboundary L 0 (fun τ => s (τ (stdSimplex.vertex 0))) = 0 ↔
      ∀ (x y : X) (γ : Path x y), (L.map (FundamentalGroupoid.fromPath (.mk γ))).hom (s x) = s y := by
  constructor
  · rintro h x y ⟨γ, rfl, rfl⟩
    let σ : C(stdSimplex ℝ (Fin 2), X) :=
      γ.comp (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), unitInterval))
    let δ : Path (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) (stdSimplex.vertex 1) :=
      { toFun := stdSimplexHomeomorphUnitInterval.symm
        continuous_toFun := stdSimplexHomeomorphUnitInterval.symm.continuous
        source' := stdSimplexHomeomorphUnitInterval.toEquiv.symm_apply_eq.2 rfl
        target' := stdSimplexHomeomorphUnitInterval.toEquiv.symm_apply_eq.2 rfl }
    have h1 := congrFun h σ
    rw [coboundary_section, Pi.zero_apply, sub_eq_zero] at h1
    have h2 := map_eq_transport (L := L) σ δ
    have h3 : δ.map σ.continuous = ⟨γ, rfl, rfl⟩ := by
      ext t
      exact congrArg γ (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)
    rw [h3] at h2
    refine (LinearMap.congr_fun h2 (s (σ (stdSimplex.vertex 0)))).trans ?_
    rw [← h1, transport_transport]
    exact LinearMap.congr_fun (transport_self (L := L) σ _) _
  · intro h
    funext σ
    rw [coboundary_section, Pi.zero_apply, sub_eq_zero]
    exact h _ _ _

/-- Example. If a loop at `x` acts on a system of rank one by a unit `u` such that `u - 1` is no
zero divisor, then every flat section vanishes at `x`; in a constant system of rank one the section
`1` is flat.  So the cohomology of degree zero sees the system. -/
theorem eq_zero_of_coboundary_eq_zero (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ) (x : X)
    (γ : Path x x)
    (hγ : IsLeftRegular (Units.val (χ.map (FundamentalGroupoid.fromPath (.mk γ))) - 1)) (s : X → R)
    (hs : coboundary (ofUnits χ) 0 (fun τ => s (τ (stdSimplex.vertex 0))) = 0) :
    s x = 0 := by
  have h : Units.val (χ.map (FundamentalGroupoid.fromPath (.mk γ))) * s x = s x :=
    (coboundary_section_eq_zero_iff (ofUnits χ) s).1 hs x x γ
  refine hγ ?_
  change (_ - 1) * s x = (_ - 1) * 0
  rw [sub_mul, h, one_mul, sub_self, mul_zero]

end Published2.LocalCoefficients.CochainTests
