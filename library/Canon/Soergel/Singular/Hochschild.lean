import Canon.Soergel.HochschildHomology
import Canon.Soergel.Singular.BraidComplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.LaurentSeries

/-!
# The coloured triply graded homology of a closable coloured braid

For a word whose colours at the end agree with those at the start the two rings acting on its
complex of singular Soergel bimodules are the same.  Applying Hochschild homology termwise and
taking the homology of the resulting complex gives the coloured triply graded homology, whose
graded Euler characteristic is a Laurent series in `q` over the Laurent polynomials in `t`.

## Main definitions

* `Soergel.Singular.colouredHomology k μ w h i j l`: homological degree `i`, weight `j`,
  Hochschild degree `l`.
* `Soergel.Singular.IsColouredEulerSeries k μ w h χ`.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {N : ℕ} {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}

namespace GradedBimoduleComplex

variable (M : GradedBimoduleComplex k wl wr) (el : Fin N → ι) (er : Fin N → κ)

/-- The Koszul chains of Hochschild degree `l`, total internal degree `p` and homological degree
`b`: the generator of the `t`-th variable has the degree of that variable. -/
def hochschildChains (l p b : ℤ) : Submodule k (Finset (Fin N) → M.carrier) :=
  Submodule.pi Set.univ fun I : Finset (Fin N) =>
    if (I.card : ℤ) = l then M.piece (p - ∑ t ∈ I, wl (el t)) b else ⊥

/-- The Koszul differential of the operators `m ↦ x_t m - m x_t`. -/
def hochschildDiff : (Finset (Fin N) → M.carrier) →ₗ[k] (Finset (Fin N) → M.carrier) :=
  koszulDiff fun t => M.xl (el t) - M.xr (er t)

/-- The Koszul cycles. -/
def hochschildCycles (l p b : ℤ) : Submodule k (Finset (Fin N) → M.carrier) :=
  M.hochschildChains el l p b ⊓ LinearMap.ker (M.hochschildDiff el er)

/-- The Koszul boundaries. -/
def hochschildBoundaries (l p b : ℤ) : Submodule k (Finset (Fin N) → M.carrier) :=
  (M.hochschildChains el (l + 1) p b).map (M.hochschildDiff el er)

theorem mem_hochschildChains {l p b : ℤ} {f : Finset (Fin N) → M.carrier} :
    f ∈ M.hochschildChains el l p b ↔ ∀ I : Finset (Fin N),
      ((I.card : ℤ) = l → f I ∈ M.piece (p - ∑ t ∈ I, wl (el t)) b) ∧
        ((I.card : ℤ) ≠ l → f I = 0) := by
  simp only [hochschildChains, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun I => ?_
  by_cases h : (I.card : ℤ) = l <;> simp [h]

theorem compLeft_d_mem_hochschildChains {l p b b' : ℤ} (hb : b + 1 = b')
    {f : Finset (Fin N) → M.carrier} (hf : f ∈ M.hochschildChains el l p b) :
    M.d.compLeft (Finset (Fin N)) f ∈ M.hochschildChains el l p b' := by
  subst hb
  rw [mem_hochschildChains] at hf ⊢
  exact fun I => ⟨fun hI => M.d_mem _ b _ ((hf I).1 hI), fun hI => by simp [(hf I).2 hI]⟩

theorem hochschildDiff_compLeft_d (f : Finset (Fin N) → M.carrier) :
    M.hochschildDiff el er (M.d.compLeft (Finset (Fin N)) f) =
      M.d.compLeft (Finset (Fin N)) (M.hochschildDiff el er f) :=
  koszulDiff_compLeft _ _ (fun t => by
    rw [LinearMap.comp_sub, LinearMap.sub_comp, M.d_xl, M.d_xr]) f

theorem compLeft_d_mem_hochschildCycles {l p b b' : ℤ} (hb : b + 1 = b')
    (f : Finset (Fin N) → M.carrier) (hf : f ∈ M.hochschildCycles el er l p b) :
    M.d.compLeft (Finset (Fin N)) f ∈ M.hochschildCycles el er l p b' := by
  refine Submodule.mem_inf.mpr ⟨M.compLeft_d_mem_hochschildChains el hb hf.1, ?_⟩
  rw [LinearMap.mem_ker, M.hochschildDiff_compLeft_d, LinearMap.mem_ker.mp hf.2, map_zero]

theorem compLeft_d_mem_hochschildBoundaries {l p b b' : ℤ} (hb : b + 1 = b')
    {f : Finset (Fin N) → M.carrier} (hf : f ∈ M.hochschildBoundaries el er l p b) :
    M.d.compLeft (Finset (Fin N)) f ∈ M.hochschildBoundaries el er l p b' := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨_, M.compLeft_d_mem_hochschildChains el hb hg, M.hochschildDiff_compLeft_d el er g⟩

/-- The Hochschild homology of one term: the Koszul cycles modulo the boundaries. -/
abbrev termHomology (l p b : ℤ) : Type :=
  ↥(M.hochschildCycles el er l p b) ⧸
    (M.hochschildBoundaries el er l p b).submoduleOf (M.hochschildCycles el er l p b)

/-- The map that the differential induces on the Hochschild homology of the terms. -/
def termHomologyMap (l p b b' : ℤ) (hb : b + 1 = b') :
    M.termHomology el er l p b →ₗ[k] M.termHomology el er l p b' :=
  Submodule.mapQ _ _
    ((M.d.compLeft (Finset (Fin N))).restrict (M.compLeft_d_mem_hochschildCycles el er hb))
    (fun _ hf => M.compLeft_d_mem_hochschildBoundaries el er hb hf)

/-- The homology in degree `b` of the complex of the Hochschild homologies of the terms. -/
abbrev termwiseHomology (l p b : ℤ) : Type :=
  ↥(LinearMap.ker (M.termHomologyMap el er l p b (b + 1) rfl)) ⧸
    (LinearMap.range (M.termHomologyMap el er l p (b - 1) b (sub_add_cancel b 1))).submoduleOf
      (LinearMap.ker (M.termHomologyMap el er l p b (b + 1) rfl))

end GradedBimoduleComplex

namespace Singular

variable (k) {n : ℕ} (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool))

/-- The `t`-th variable of `R^μ`, the variables being listed slot by slot. -/
def colourVarAt (μ : Fin n → ℕ) (t : Fin (∑ s, μ s)) : ColourVar μ := finSigmaFinEquiv.symm t

/-- The variable of the same slot and coefficient of the ring at the end of a closable word. -/
def endVarAt (h : endColours w μ = μ) (t : Fin (∑ s, μ s)) : ColourVar (endColours w μ) :=
  ⟨(colourVarAt μ t).1, Fin.cast (congrFun h _).symm (colourVarAt μ t).2⟩

set_option backward.inferInstanceAs.wrap false in
/-- The coloured triply graded homology of a closable coloured braid word: in homological degree
`i`, weight `j` and Hochschild degree `l`, the homology in degree `i` of the complex obtained
from `F(β)` by applying to every term the Hochschild homology over `R^μ`, computed by the Koszul
complex on the differences of the left and right actions of the variables.  The weight is the
internal degree in the grading of the Koszul complex in which its differential has degree zero. This
is the source's invariant, the second page of the spectral sequence of the sheaf of the closed
braid, by `FurtherNotions.WebsterWilliamson.exists_isPerverse_page_colouredClosure`.

See more: webster-williamson-geometric-construction-colored p.25
Convention: `(i, j, l)` = homological degree, weight = total internal degree (a Koszul generator has the degree of its variable), Hochschild degree; no shift; any commutative coefficients; by bimodules (p.22-25), not by a sheaf; proved isomorphic, for all colours, to the page of the sheaf's spectral sequence that is the source's invariant: over the algebraic closure of `ℚ_ℓ`, with the sheaf of the diagram of the closure, whose spectral sequence is by p.6 that of the sheaf on GL_N. In full: defined by bimodules (p.22-25), not by the sheaf on GL_N; the source takes a page of the spectral sequence of that sheaf and states on this page that it is this homology. The library proves this for all colours, and for all colours that this is the homology of the complex of the `ℓ`-adic cohomology of the closed webs of the word, in degree `j - l`. -/
def colouredHomology (h : endColours w μ = μ) (i j l : ℤ) : Type :=
  (braidComplex k μ w).termwiseHomology (colourVarAt μ) (endVarAt μ w h) l j i
deriving AddCommGroup, Module k


/-- The Laurent series `χ`, in `q` over the Laurent polynomials in `t`, is the graded Euler
characteristic of the coloured homology of a closable coloured braid word over the field `K`:
every homogeneous part has finite dimension, only finitely many are not zero in each degree `j`,
none is below some degree, and the coefficient of `q ^ j t ^ k` in `χ` is the alternating sum over
the homological degree `i` of the dimensions of the parts of weight `j - k` and Hochschild
degree `-k`.

See more: webster-williamson-geometric-construction-colored p.26
See more: webster-williamson-geometric-construction-colored p.16
Convention: `Eul(L)` of p.26 in its own `q`, `t`, `j`, `k`: as on p.16 `j - k` is the weight (the internal degree), and `k` is minus the Hochschild degree; `(-1) ^ ℓ = (-1) ^ i`; coloured braids as on p.27; a relation, so no default value occurs. -/
def IsColouredEulerSeries (K : Type) [Field K] (μ : Fin n → ℕ)
    (w : List (Fin (n - 1) × Bool)) (h : endColours w μ = μ)
    (χ : LaurentSeries (LaurentPolynomial ℤ)) : Prop :=
  (∀ i j l, Module.Finite K (colouredHomology K μ w h i j l)) ∧
    (∃ j₀ : ℤ, ∀ j < j₀, ∀ i k, Subsingleton (colouredHomology K μ w h i (j - k) (-k))) ∧
    (∀ j, {p : ℤ × ℤ |
      Nontrivial (colouredHomology K μ w h p.1 (j - p.2) (-p.2))}.Finite) ∧
    ∀ j : ℤ, χ.coeff j = ∑ᶠ p : ℤ × ℤ,
      ((p.1.negOnePow : ℤ) *
          (Module.finrank K (colouredHomology K μ w h p.1 (j - p.2) (-p.2)) : ℤ)) •
        (LaurentPolynomial.T p.2 : LaurentPolynomial ℤ)

end Singular

end Soergel
