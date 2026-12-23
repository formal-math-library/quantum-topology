import Canon.Soergel.Basic

/-!
# Hochschild homology of graded bimodules and triply graded homology

A bimodule over the polynomial ring `R` in `n` variables is a module with commuting left and
right multiplications by the variables, and its Hochschild homology is the homology of a Koszul
complex made of copies of the bimodule.  Applied to every term of a complex of graded
bimodules, Hochschild homology gives a complex of graded modules for every Hochschild degree;
the cohomology of these complexes is the triply graded homology of the complex of bimodules.
For the Rouquier complex of a braid word this is the triply graded link homology of Khovanov
and Rozansky in the form given by Khovanov.

## Main definitions

* `Soergel.hochschildHomology M i p b`: the part of polynomial degree `p` of the `i`-th
  Hochschild homology of the term of homological degree `b` of `M`.
* `Soergel.tripleHomology M i p k`: the part of Hochschild degree `i`, polynomial degree `p`
  and cohomological degree `k` of the triply graded homology of `M`.

The helper definition `Soergel.koszulDiff` gives the Koszul differential of a family of
commuting endomorphisms, and `Soergel.hochschildHomologyMap` is the map that the differential
of `M` induces on Hochschild homology.  The Hochschild cohomology of
`Canon.Soergel.Hochschild` is computed from the same Koszul resolution; the two are isomorphic
up to a change of the degrees.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

/-- The differential of the Koszul complex of a family `θ` of endomorphisms of a module `V`.
A chain is a function `f` from the subsets of the index set to `V`; it stands for the sum of
the symbols `f I ⊗ ⌊I⌋`.  The differential sends `v ⊗ ⌊I⌋` to the sum over `i ∈ I` of
`± θ i v ⊗ ⌊I \ {i}⌋`, with the minus sign when `I` has an odd number of elements less than
`i`.  So the value of the differential of `f` at a set `J` is the sum over the `i` outside `J`
of these signs times `θ i (f (J ∪ {i}))`. -/
def koszulDiff {V : Type} [AddCommGroup V] [Module k V] (θ : Fin n → V →ₗ[k] V) :
    (Finset (Fin n) → V) →ₗ[k] (Finset (Fin n) → V) where
  toFun f J :=
    ∑ i ∈ Jᶜ, ((-1 : ℤ) ^ ((insert i J).filter (fun j => j < i)).card) • θ i (f (insert i J))
  map_add' f g := by
    funext J
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    funext J
    simp [Finset.smul_sum, smul_comm c]

section Koszul

variable {V : Type} [AddCommGroup V] [Module k V]

/-- A linear map that commutes with every `θ i` commutes with the Koszul differential. -/
theorem koszulDiff_compLeft (θ : Fin n → V →ₗ[k] V) (g : V →ₗ[k] V)
    (hg : ∀ i, g ∘ₗ θ i = θ i ∘ₗ g) (f : Finset (Fin n) → V) :
    koszulDiff θ (g.compLeft (Finset (Fin n)) f) = g.compLeft (Finset (Fin n)) (koszulDiff θ f) := by
  funext J
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compLeft_apply,
    Function.comp_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (LinearMap.congr_fun (hg _) _).symm

end Koszul

namespace BimoduleComplex

variable (M : BimoduleComplex k n)

/-- The Koszul chains of Hochschild degree `i`, polynomial degree `p` and homological degree
`b` of a complex of graded bimodules: the functions on the subsets of the set of variables that
vanish outside the subsets of cardinality `i` and take their values in `M.piece p b`. -/
def koszulChains (i p b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  Submodule.pi Set.univ (fun I : Finset (Fin n) => if (I.card : ℤ) = i then M.piece p b else ⊥)

/-- The differential of the Koszul complex that computes Hochschild homology: the Koszul
differential of the endomorphisms `m ↦ x_i m - m x_i`. -/
def hochschildDiff : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  koszulDiff (fun i => M.xl i - M.xr i)

/-- The Koszul cycles of Hochschild degree `i`, polynomial degree `p` and homological degree
`b`. -/
def hochschildCycles (i p b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  M.koszulChains i p b ⊓ LinearMap.ker M.hochschildDiff

/-- The Koszul boundaries of Hochschild degree `i`, polynomial degree `p` and homological
degree `b`: the images of the chains of Hochschild degree `i + 1`, whose coefficients have
internal degree `p - 2`. -/
def hochschildBoundaries (i p b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  (M.koszulChains (i + 1) (p - 2) b).map M.hochschildDiff

theorem mem_koszulChains {i p b : ℤ} {f : Finset (Fin n) → M.carrier} :
    f ∈ M.koszulChains i p b ↔
      ∀ I : Finset (Fin n),
        ((I.card : ℤ) = i → f I ∈ M.piece p b) ∧ ((I.card : ℤ) ≠ i → f I = 0) := by
  simp only [koszulChains, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun I => ?_
  by_cases h : (I.card : ℤ) = i <;> simp [h]

theorem compLeft_d_mem_koszulChains {i p b b' : ℤ} (hb : b + 1 = b')
    {f : Finset (Fin n) → M.carrier} (hf : f ∈ M.koszulChains i p b) :
    M.d.compLeft (Finset (Fin n)) f ∈ M.koszulChains i p b' := by
  subst hb
  rw [mem_koszulChains] at hf ⊢
  intro I
  refine ⟨fun hI => M.d_mem p b _ ((hf I).1 hI), fun hI => ?_⟩
  simp [(hf I).2 hI]

theorem hochschildDiff_compLeft_d (f : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (M.d.compLeft (Finset (Fin n)) f) =
      M.d.compLeft (Finset (Fin n)) (M.hochschildDiff f) := by
  refine koszulDiff_compLeft _ _ (fun i => ?_) f
  rw [LinearMap.comp_sub, LinearMap.sub_comp, M.d_xl, M.d_xr]

theorem compLeft_d_mem_hochschildCycles {i p b b' : ℤ} (hb : b + 1 = b')
    (f : Finset (Fin n) → M.carrier) (hf : f ∈ M.hochschildCycles i p b) :
    M.d.compLeft (Finset (Fin n)) f ∈ M.hochschildCycles i p b' := by
  refine Submodule.mem_inf.mpr ⟨M.compLeft_d_mem_koszulChains hb hf.1, ?_⟩
  rw [LinearMap.mem_ker, M.hochschildDiff_compLeft_d, LinearMap.mem_ker.mp hf.2, map_zero]

theorem compLeft_d_mem_hochschildBoundaries {i p b b' : ℤ} (hb : b + 1 = b')
    {f : Finset (Fin n) → M.carrier} (hf : f ∈ M.hochschildBoundaries i p b) :
    M.d.compLeft (Finset (Fin n)) f ∈ M.hochschildBoundaries i p b' := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨_, M.compLeft_d_mem_koszulChains hb hg, M.hochschildDiff_compLeft_d g⟩

end BimoduleComplex

set_option backward.inferInstanceAs.wrap false in
/-- `hochschildHomology M i p b` is the part of polynomial degree `p` of the `i`-th Hochschild
homology `HH_i(R, M^b)` of the graded bimodule `M^b`, the term of homological degree `b` of the
complex `M` of graded bimodules over the polynomial ring `R` in `n` variables of degree two.

It is the homology of the Koszul complex of `M^b`.  A chain of degree `i` is a family `(m_I)`
of elements of `M^b` indexed by the sets `I` of `i` variables, written as the sum of the
`m_I ⊗ ⌊I⌋`; the differential sends `m ⊗ ⌊I⌋` to the sum over `i ∈ I` of
`± (x_i m - m x_i) ⊗ ⌊I \ {i}⌋`, with the minus sign when `I` has an odd number of elements
less than `i`.  The classes of polynomial degree `p` are those of the cycles all of whose
coefficients `m_I` have internal degree `p`; a boundary of this kind comes from a chain of
degree `i + 1` with coefficients of internal degree `p - 2`.  In the grading of the Koszul
complex in which its differential has degree zero such a class has degree `p + 2 * i`.
The three indices are integers; the homology is zero unless `0 ≤ i ≤ n`.

See more: khovanov-triply-graded p.2
Convention: the polynomial degree of a class is the internal degree of the coefficients of a cycle that represents it, that is, its degree in the grading of the Koszul complex minus twice the Hochschild degree. -/
def hochschildHomology (M : BimoduleComplex k n) (i p b : ℤ) : Type :=
  ↥(M.hochschildCycles i p b) ⧸
    (M.hochschildBoundaries i p b).submoduleOf (M.hochschildCycles i p b)
deriving AddCommGroup, Module k

/-- The class in Hochschild homology of a Koszul cycle. -/
def hochschildHomology.mk (M : BimoduleComplex k n) (i p b : ℤ) :
    ↥(M.hochschildCycles i p b) →ₗ[k] hochschildHomology M i p b :=
  Submodule.mkQ _

theorem hochschildHomology.mk_surjective (M : BimoduleComplex k n) (i p b : ℤ) :
    Function.Surjective (hochschildHomology.mk M i p b) :=
  Submodule.mkQ_surjective _

theorem hochschildHomology.mk_eq_zero_iff (M : BimoduleComplex k n) (i p b : ℤ)
    (x : ↥(M.hochschildCycles i p b)) :
    hochschildHomology.mk M i p b x = 0 ↔
      (x : Finset (Fin n) → M.carrier) ∈ M.hochschildBoundaries i p b :=
  Submodule.Quotient.mk_eq_zero _

/-- The map that the differential of a complex of graded bimodules induces on Hochschild
homology, from homological degree `b` to homological degree `b' = b + 1`. -/
def hochschildHomologyMap (M : BimoduleComplex k n) (i p b b' : ℤ) (hb : b + 1 = b') :
    hochschildHomology M i p b →ₗ[k] hochschildHomology M i p b' :=
  Submodule.mapQ ((M.hochschildBoundaries i p b).submoduleOf (M.hochschildCycles i p b))
    ((M.hochschildBoundaries i p b').submoduleOf (M.hochschildCycles i p b'))
    ((M.d.compLeft (Finset (Fin n))).restrict (M.compLeft_d_mem_hochschildCycles hb))
    (fun _ hf => M.compLeft_d_mem_hochschildBoundaries hb hf)

theorem hochschildHomologyMap_mk (M : BimoduleComplex k n) (i p b b' : ℤ) (hb : b + 1 = b')
    (x : ↥(M.hochschildCycles i p b)) :
    hochschildHomologyMap M i p b b' hb (hochschildHomology.mk M i p b x) =
      hochschildHomology.mk M i p b'
        ⟨M.d.compLeft (Finset (Fin n)) x, M.compLeft_d_mem_hochschildCycles hb x x.2⟩ :=
  rfl

set_option backward.inferInstanceAs.wrap false in
/-- `tripleHomology M i p k` is the part of Hochschild degree `i`, polynomial degree `p` and
cohomological degree `k` of the triply graded homology of a complex `M` of graded bimodules
over the polynomial ring in `n` variables.  Taking the `i`-th Hochschild homology of every
term of `M` gives a complex of graded modules, with the maps induced by the differential of
`M`; its part of polynomial degree `p` has the module `hochschildHomology M i p b` in degree
`b`.  The triply graded homology is the cohomology of this complex in degree `k`: the kernel of
the map from degree `k` to degree `k + 1` modulo the image of the map from degree `k - 1`.
For the Rouquier complex of a braid word it is the triply graded homology `HHH` of the word.

See more: khovanov-triply-graded p.7
Convention: the three degrees are the Hochschild degree, the polynomial degree of the Hochschild homology and the cohomological degree of the complex, in this order, with no shift. -/
def tripleHomology (M : BimoduleComplex k n) (i p b : ℤ) : Type :=
  ↥(LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl)) ⧸
    (LinearMap.range (hochschildHomologyMap M i p (b - 1) b (sub_add_cancel b 1))).submoduleOf
      (LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl))
deriving AddCommGroup, Module k

end Soergel
