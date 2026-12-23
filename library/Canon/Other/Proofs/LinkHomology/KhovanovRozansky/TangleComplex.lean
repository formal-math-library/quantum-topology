import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedCube
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MatrixFactorization.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# The Khovanov–Rozansky complex of a marked tangle diagram

The complex `C(D)` is the cube of the factorizations of the resolutions: at each crossing two
resolutions are joined by `χ₀` or `χ₁`. It is an object of the homotopy category of complexes
over `hmf_w`, where the potential `w` is read off at the boundary points.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {ι : Type} [Fintype ι]

lemma isHomogeneousMap_proj (M : ι → MatrixFactorization n w) (i : ι) :
    IsHomogeneousMap (M := (pi M).toGradedFreeModule) (N := (M i).toGradedFreeModule)
      (LinearMap.proj i) 0 0 := fun ⟨j, a⟩ c m h => by
  classical
  change ((M i).basis.repr ((Pi.basis fun i => (M i).basis) ⟨j, a⟩ i) c).coeff m ≠ 0 at h
  rw [Pi.basis_apply] at h
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same] at h
    exact isHomogeneousMap_id (M := (M i).toGradedFreeModule) a c m h
  · simp [Pi.single_eq_of_ne hij] at h

lemma isHomogeneousMap_pi {M : MatrixFactorization n w} (N : ι → MatrixFactorization n w)
    (f : ∀ i, M.Carrier →ₗ[MvPolynomial σ ℚ] (N i).Carrier) {k : ℤ} {p : ZMod 2}
    (hf : ∀ i, IsHomogeneousMap (f i) k p) :
    IsHomogeneousMap (M := M.toGradedFreeModule) (N := (pi N).toGradedFreeModule)
      (LinearMap.pi f) k p :=
  fun a ⟨i, c⟩ m h => hf i a c m h

end MatrixFactorization

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ) {ε : Fin b → Bool}
  (hε : D.isInward = ε)

/-- The Koszul part of `C(Γ)` for the resolution `Γ` with wide edges at the crossings in `s`, over
the polynomials in the boundary points: the tensor product of `C_t` over the wide edges and of `L`
over the arcs. The factors `A⟨1⟩` of the markless circles are the index `CircleBasis` below; the
potential is written with the given directions at the boundary, which are those of the diagram. -/
def koszulPart (s : Finset (Fin D.numCrossings)) :
    MatrixFactorization n (boundaryPotential n ε) :=
  koszulFactorization (μ.first n s) (μ.second s) (μ.rowDegree n s) (-(s.card : ℤ))
    (hε ▸ μ.sum_first_mul_second n s) (fun r => (μ.hasTotalDegree_rows n s r).1)
    (fun r => (μ.hasTotalDegree_rows n s r).2)

variable (D) in
/-- The homological degree of a resolution: a wide edge counts `-1` at a right-handed crossing
and `1` at a left-handed one, a pair of arcs `0`. -/
def height (s : Finset (Fin D.numCrossings)) : ℤ :=
  ∑ c ∈ s, if D.isPositive c then -1 else 1

variable (D) in
/-- The quantum shift of a resolution: `{n}` at a wide edge and `{n - 1}` at a pair of arcs of a
right-handed crossing, `{-n}` and `{1 - n}` at a left-handed one. -/
def quantumShift (s : Finset (Fin D.numCrossings)) : ℤ :=
  ∑ c, if D.isPositive c then (if c ∈ s then (n : ℤ) else n - 1)
    else (if c ∈ s then -(n : ℤ) else 1 - n)

/-- An element of the monomial basis of the tensor product of `A⟨1⟩` over the markless circles. -/
abbrev CircleBasis : Type := μ.MarklessCircle → Fin n

/-- The degree of a basis vector of the tensor product of `A⟨1⟩`: `X ^ e` has degree
`2 e + 1 - n`. -/
def circleDegree (e : μ.CircleBasis n) : ℤ := ∑ f, (2 * ((e f : ℕ) : ℤ) + 1 - n)

/-- The resolutions of homological degree `i`, each with a basis vector for the markless
circles. -/
abbrev Summand (i : ℤ) : Type :=
  {s : Finset (Fin D.numCrossings) // height D s = i} × μ.CircleBasis n

/-- The summand of `C(D)` of a resolution and a basis vector of the markless circles: `⟨1⟩` for
each markless circle, and the quantum shifts. -/
def summand (i : ℤ) (x : μ.Summand n i) : MatrixFactorization n (boundaryPotential n ε) :=
  (μ.koszulPart n hε x.1.1).shift (Fintype.card μ.MarklessCircle : ZMod 2)
    (quantumShift D n x.1.1 + μ.circleDegree n x.2)

/-- The term of `C(D)` in homological degree `i`. -/
def chains (i : ℤ) : MatrixFactorization n (boundaryPotential n ε) :=
  MatrixFactorization.pi (μ.summand n hε i)

lemma height_symmDiff {s : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (hc : c ∈ s ↔ D.isPositive c = false) : height D s = height D (symmDiff s {c}) + 1 := by
  unfold height
  by_cases hp : D.isPositive c = true
  · have hcs : c ∉ s := fun h => by simp [hp] at hc; exact hc h
    have : symmDiff s {c} = insert c s := by
      ext r
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hr : r = c <;> simp [hr, hcs]
    rw [this, Finset.sum_insert hcs, if_pos hp]
    ring
  · have hcs : c ∈ s := hc.2 (by simpa using hp)
    have : symmDiff s {c} = s.erase c := by
      ext r
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hr : r = c <;> simp [hr, hcs]
    rw [this, ← Finset.sum_erase_add _ _ hcs, if_neg hp]

lemma quantumShift_symmDiff {s : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (hc : c ∈ s ↔ D.isPositive c = false) :
    quantumShift D n s = quantumShift D n (symmDiff s {c}) - 1 := by
  unfold quantumShift
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ c),
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ c)]
  have he : ∀ a ∈ (Finset.univ : Finset (Fin D.numCrossings)).erase c,
      (a ∈ symmDiff s {c} ↔ a ∈ s) := fun a ha => by
    simp [Finset.mem_symmDiff, Finset.ne_of_mem_erase ha]
  rw [Finset.sum_congr rfl fun a ha =>
    show (if D.isPositive a then (if a ∈ symmDiff s {c} then (n : ℤ) else n - 1)
      else (if a ∈ symmDiff s {c} then -(n : ℤ) else 1 - n)) =
      (if D.isPositive a then (if a ∈ s then (n : ℤ) else n - 1)
        else (if a ∈ s then -(n : ℤ) else 1 - n)) by simp only [he a ha]]
  by_cases hp : D.isPositive c = true
  · have hcs : c ∉ s := fun h => by simp [hp] at hc; exact hc h
    simp [hp, hcs, Finset.mem_symmDiff]
    ring
  · have hcs : c ∈ s := hc.2 (by simpa using hp)
    simp [hp, hcs, Finset.mem_symmDiff]

/-- The edge of the cube at the crossing `c` into the summand `y`, out of the neighbouring
summand. -/
def edgeHom (i : ℤ) (y : μ.Summand n (i + 1)) (c : Fin D.numCrossings) (h : EndsAt D y.1.1 c) :
    (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ] (μ.summand n hε (i + 1) y).Carrier :=
  (LinearMap.restrictScalars (M := Finset (Fin μ.numRows) → μ.Ring)
      (M₂ := Finset (Fin μ.numRows) → μ.Ring) (MvPolynomial (Fin b) ℚ)
      (μ.neighbourMap n y.1.1 c)) ∘ₗ
    LinearMap.proj (R := MvPolynomial (Fin b) ℚ)
      (φ := fun _ : μ.Summand n i => Finset (Fin μ.numRows) → μ.Ring)
      (⟨symmDiff y.1.1 {c}, by linarith [height_symmDiff h, y.1.2]⟩, y.2)

/-- The component of the differential of `C(D)` into the resolution and basis vector `y`: the
signed sum of the maps at the crossings at which an edge of the cube ends there, the sign being
`-1` to the number of wide edges at later crossings. -/
def component (i : ℤ) (y : μ.Summand n (i + 1)) :
    (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ] (μ.summand n hε (i + 1) y).Carrier :=
  ∑ c, if h : EndsAt D y.1.1 c then edgeSign D y.1.1 c • μ.edgeHom n hε i y c h else 0

lemma component_isHomogeneousMap (i : ℤ) (y : μ.Summand n (i + 1)) :
    IsHomogeneousMap (μ.component n hε i y) 0 0 := by
  refine Finset.sum_induction _ (fun f => IsHomogeneousMap f 0 0) (fun f g hf hg => hf.add hg)
    (isHomogeneousMap_zero 0 0) fun c _ => ?_
  by_cases h : EndsAt D y.1.1 c
  · rw [dif_pos h]
    have hcomp : IsHomogeneousMap (M := (μ.chains n hε i).toGradedFreeModule)
        (N := (μ.summand n hε (i + 1) y).toGradedFreeModule) (μ.edgeHom n hε i y c h) 0 0 := by
      have hmap : IsHomogeneousMap
          (M := (μ.summand n hε i (⟨symmDiff y.1.1 {c}, by
            linarith [height_symmDiff h, y.1.2]⟩, y.2)).toGradedFreeModule)
          (N := (μ.summand n hε (i + 1) y).toGradedFreeModule)
          (LinearMap.restrictScalars (M := Finset (Fin μ.numRows) → μ.Ring)
            (M₂ := Finset (Fin μ.numRows) → μ.Ring) (MvPolynomial (Fin b) ℚ)
            (μ.neighbourMap n y.1.1 c)) 0 0 := fun u v m hm => by
        obtain ⟨h₁, h₂⟩ := μ.neighbourMap_isHomogeneousMap n y.1.1 c u v m hm
        have hq := quantumShift_symmDiff n h
        refine ⟨?_, ?_⟩
        · simp only [summand, MatrixFactorization.shift, koszulPart, koszulFactorization,
            koszulModule] at h₁ ⊢
          rw [h₁]
          ring
        · simp only [summand, MatrixFactorization.shift, koszulPart, koszulFactorization,
            koszulModule] at h₂ ⊢
          omega
      have := (isHomogeneousMap_proj (μ.summand n hε i) (⟨symmDiff y.1.1 {c}, by
        linarith [height_symmDiff h, y.1.2]⟩, y.2)).comp hmap
      simp only [add_zero] at this
      exact this
    rw [edgeSign]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (y.1.1.filter fun a => c < a).card) with hu | hu
    · rw [hu, Units.val_one, one_smul]
      exact hcomp
    · rw [hu, Units.val_neg, Units.val_one, neg_one_smul]
      exact hcomp.neg
  · rw [dif_neg h]
    exact isHomogeneousMap_zero 0 0

/-- The differential of `C(D)` as a linear map. -/
def cubeMap (i : ℤ) :
    (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ] (μ.chains n hε (i + 1)).Carrier :=
  LinearMap.pi (μ.component n hε i)

lemma cubeMap_apply (i : ℤ) (v : (μ.chains n hε i).Carrier) (y : μ.Summand n (i + 1)) :
    cubeMap μ n hε i v y = ∑ c, if h : EndsAt D y.1.1 c then
      edgeSign D y.1.1 c •
        (μ.neighbourMap n y.1.1 c
          (v (⟨symmDiff y.1.1 {c}, by linarith [height_symmDiff h, y.1.2]⟩, y.2)) :
            Finset (Fin μ.numRows) → μ.Ring)
      else 0 := by
  show μ.component n hε i y v = _
  rw [component, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : EndsAt D y.1.1 c
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; rfl

lemma cubeMap_comm (i : ℤ) :
    (μ.chains n hε (i + 1)).differential ∘ₗ μ.cubeMap n hε i =
      μ.cubeMap n hε i ∘ₗ (μ.chains n hε i).differential := by
  refine LinearMap.ext fun v => funext fun y => ?_
  show (μ.summand n hε (i + 1) y).differential (μ.cubeMap n hε i v y) =
    μ.cubeMap n hε i ((μ.chains n hε i).differential v) y
  rw [cubeMap_apply, cubeMap_apply]
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun c _ => ?_)
  split
  · refine (map_zsmul _ _ _).trans (congrArg _ ?_)
    show (μ.summand n hε (i + 1) y).differential (μ.neighbourMap n y.1.1 c _) =
      μ.neighbourMap n y.1.1 c ((μ.summand n hε i _).differential _)
    simp only [summand, shift_differential]
    split_ifs
    · exact μ.neighbourMap_koszulDifferential n y.1.1 c _
    · exact (congrArg Neg.neg (μ.neighbourMap_koszulDifferential n y.1.1 c _)).trans
        (map_neg _ _).symm
  · exact map_zero _

/-- The differential of `C(D)`. -/
def cubeDifferential (i : ℤ) : μ.chains n hε i ⟶ μ.chains n hε (i + 1) :=
  ⟨μ.cubeMap n hε i, isHomogeneousMap_pi _ _ (μ.component_isHomogeneousMap n hε i),
    μ.cubeMap_comm n hε i⟩

lemma cubeMap_cubeMap (i : ℤ) (v : (μ.chains n hε i).Carrier) :
    μ.cubeMap n hε (i + 1) (μ.cubeMap n hε i v) = 0 := by
  classical
  funext y
  let val : Finset (Fin D.numCrossings) → Finset (Fin μ.numRows) → μ.Ring := fun t =>
    if ht : height D t = i then v (⟨t, ht⟩, y.2) else 0
  have hval : ∀ (t : Finset (Fin D.numCrossings)) (ht : height D t = i),
      v (⟨t, ht⟩, y.2) = val t := fun t ht => by simp [val, ht]
  refine Eq.trans ?_ (μ.sum_edge_edge n y.1.1 val)
  refine (cubeMap_apply μ n hε (i + 1) _ y).trans (Finset.sum_congr rfl fun c _ => ?_)
  by_cases h : EndsAt D y.1.1 c
  · rw [dif_pos h, if_pos h]
    refine congrArg (fun g : Finset (Fin μ.numRows) → μ.Ring =>
      edgeSign D y.1.1 c • μ.neighbourMap n y.1.1 c g) ?_
    refine (cubeMap_apply μ n hε i v _).trans (Finset.sum_congr rfl fun d _ => ?_)
    by_cases hd : EndsAt D (symmDiff y.1.1 {c}) d
    · refine (dif_pos hd).trans (Eq.trans ?_ (if_pos hd).symm)
      exact congrArg (fun g : Finset (Fin μ.numRows) → μ.Ring =>
        edgeSign D (symmDiff y.1.1 {c}) d • μ.neighbourMap n (symmDiff y.1.1 {c}) d g)
        (hval (symmDiff (symmDiff y.1.1 {c}) {d})
          (by linarith [height_symmDiff h, height_symmDiff hd, y.1.2]))
    · exact (dif_neg hd).trans (if_neg hd).symm
  · rw [dif_neg h, if_neg h]

lemma chains_hasFiniteCohomology (i : ℤ) : (μ.chains n hε i).HasFiniteCohomology :=
  hasFiniteCohomology_pi _ fun x => hasFiniteCohomology_shift
    (hasFiniteCohomology_koszul (shift := μ.rowDegree n x.1.1) (offset := -(x.1.1.card : ℤ))
      (hw := hε ▸ μ.sum_first_mul_second n x.1.1)
      (ha := fun r => (μ.hasTotalDegree_rows n x.1.1 r).1)
      (hb := fun r => (μ.hasTotalDegree_rows n x.1.1 r).2) n (μ.X_pow_mem_entryIdeal n x.1.1)) _ _

/-- The term of `C(D)` in homological degree `i`, as an object of `hmf_w`. -/
def chainsObj (i : ℤ) : HMF n (boundaryPotential n ε) :=
  ⟨⟨μ.chains n hε i⟩, μ.chains_hasFiniteCohomology n hε i⟩

/-- The complex `C(D)` as a complex of factorizations up to homotopy. -/
def cubeComplex : CochainComplex (HMF n (boundaryPotential n ε)) ℤ :=
  CochainComplex.of (μ.chainsObj n hε)
    (fun i => ObjectProperty.homMk
      ((CategoryTheory.Quotient.functor _).map (μ.cubeDifferential n hε i)))
    fun i => by
      apply ObjectProperty.hom_ext
      rw [ObjectProperty.FullSubcategory.comp_hom]
      refine ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans ?_
      have h : μ.cubeDifferential n hε i ≫ μ.cubeDifferential n hε (i + 1) = 0 :=
        MatrixFactorization.hom_ext (LinearMap.ext fun v => μ.cubeMap_cubeMap n hε i v)
      exact congrArg (CategoryTheory.Quotient.functor _).map h

/-- The Khovanov–Rozansky complex `C(D)` of a marked tangle diagram, in the homotopy category of
complexes over `hmf_w`: the tensor product over all crossings of the two-term complexes of their
resolutions, joined by `χ₀` or `χ₁`, with `L` for the arcs and `A⟨1⟩` for the markless circles.
So `C(D)` and `C(D')` are isomorphic when the two numbers of crossings have one parity, as
at a second or third move, and at a kink the cyclic degree moves by `⟨1⟩`
(`tangleComplex_invariant`). The directions `ε` at the boundary,
which are those of `D`, give the signs in `w`.




-/
def tangleComplex : HomotopyCategory (HMF n (boundaryPotential n ε)) (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient _ _).obj (μ.cubeComplex n hε)

end Marking

end Canon.LinkHomology.KhovanovRozansky
