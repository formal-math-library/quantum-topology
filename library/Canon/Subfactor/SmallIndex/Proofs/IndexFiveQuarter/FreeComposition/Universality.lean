/-
The standard invariant of a subfactor whose relative commutants are the image of the
Fuss–Catalan algebras depends on the two indices alone.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.FreeComposition.RowIso
import Canon.Lemmas.Subfactor.Intermediate.Generation
import Canon.Lemmas.Subfactor.Intermediate.Sequence
import Canon.Lemmas.Subfactor.TraceExpectationChoice
import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleOperations
import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleValues
import Canon.Subfactor.TowerPlanarAlgebra
import Canon.Lemmas.PlanarAlgebra.RelabelOperations
import Canon.Subfactor.Witnesses.RelativeCommutantTracial
import Canon.Subfactor.Witnesses.RelativeCommutantLattice
import Canon.TemperleyLieb.FussCatalan.PlanarMorphism

/-!
# Universality of the free composition

Let the planar algebra of the Jones tower of an extremal inclusion be the image of a morphism of
the Fuss–Catalan planar algebra with loop values `b`, `a` whose kernel is the space of negligible
elements. Then all of the tower that the standard invariant sees is determined by `a` and `b`:
two such inclusions have isomorphic lattices of relative commutants.

## Main definitions

* `FarTopology.Subfactor.FreeComposition.IsFussCatalanImage`

## Main results

* `FarTopology.Subfactor.FreeComposition.IsFussCatalanImage.exists_starAlgEquiv`
* `FarTopology.Subfactor.FreeComposition.IsFussCatalanImage.isomorphic_lattice`
-/

open PlanarAlgebraB TemperleyLiebB

namespace FarTopology.Subfactor.FreeComposition

open _root_.Subfactor

universe u v w z

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {B' : Type v} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']

/-- The planar algebra `Φ` of a Jones tower of `N ⊆ M` is the image of the Fuss–Catalan planar
algebra with loop values `b`, `a` under `Ψ`, modulo the negligible elements. -/
structure IsFussCatalanImage (a b : ℝ) (N M : VonNeumannAlgebra H)
    (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
    {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
    (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl)
    (Ψ : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T 0) (T k)) :
    Prop where
  /-- `Φ` is the planar algebra of the tower. -/
  planar : IsTowerPlanarAlgebra N M (a * b) T e tr Φ
  /-- `Ψ` commutes with all tangles. -/
  morphism : FussCatalan.IsPlanarMorphism ![(b : ℂ), (a : ℂ)] Φ Ψ
  /-- `Ψ` respects adjoints. -/
  map_adjoint : ∀ k x, Ψ k (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] k x) = star (Ψ k x)
  /-- The kernel is the space of negligible elements. -/
  map_eq_zero_iff : ∀ k x, Ψ k x = 0 ↔ ∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] k
    (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] k y * x) = 0
  /-- `Ψ` fills every level. -/
  surjective : ∀ k, Function.Surjective (Ψ k)

namespace IsFussCatalanImage

variable {a b : ℝ} {N M : VonNeumannAlgebra H} {P R : VonNeumannAlgebra K}
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl}
  {Ψ : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T 0) (T k)}
  {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'} {tr' : B' →ₗ[ℂ] ℂ}
  {incl' : ∀ k, relativeCommutant (T' 0) (T' k) →ₐ[ℂ] relativeCommutant (T' 0) (T' (k + 1))}
  {Φ' : Presentation ℂ (fun k => relativeCommutant (T' 0) (T' k))
    (fun k => relativeCommutant (T' 0) (T' k)) incl'}
  {Ψ' : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T' 0) (T' k)}
  (h : IsFussCatalanImage a b N M T e tr Φ Ψ)
  (h' : IsFussCatalanImage a b P R T' e' tr' Φ' Ψ')

include h

/-- The image of the value of a tangle is the value of the relabelled tangle. -/
theorem map_tangleMap {n : ℕ}
    (S : TangleB (fun j => FussCatalan ℂ ![(b : ℂ), (a : ℂ)] j) false n n) :
    Ψ n (FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] S) =
      Φ.toFun n (MonoidAlgebra.of ℂ _ (TangleB.relabel (fun j => Ψ j) S)) := by
  obtain ⟨w, hw, rfl⟩ := S.exists_ofWord
  rw [FussCatalan.tangleMap_ofWord]
  exact h.morphism.2 n w hw

/-- The morphism is unital. -/
theorem map_one (n : ℕ) : Ψ n 1 = 1 := by
  have := h.map_tangleMap (1 : TangleB (fun j => FussCatalan ℂ ![(b : ℂ), (a : ℂ)] j) false n n)
  rwa [FussCatalan.tangleMap_one, TangleB.relabel_one, Φ.toFun_of_one] at this

/-- The morphism is multiplicative. -/
theorem map_mul (n : ℕ) (x y : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n) :
    Ψ n (x * y) = Ψ n x * Ψ n y := by
  have := h.map_tangleMap (TangleB.box x * TangleB.box y)
  rwa [FussCatalan.tangleMap_mul, FussCatalan.tangleMap_box, FussCatalan.tangleMap_box,
    TangleB.relabel_mul, TangleB.relabel_box, TangleB.relabel_box, Φ.toFun_of_mul,
    (h.planar.2.2.1 n _).1, (h.planar.2.2.1 n _).1] at this

/-- The morphism commutes with the inclusions. -/
theorem coe_map_incl (n : ℕ) (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n) :
    (Ψ (n + 1) (FussCatalan.incl ![(b : ℂ), (a : ℂ)] n x) : B) = Ψ n x := by
  have := h.map_tangleMap (TangleB.box x).addStrand
  rw [FussCatalan.tangleMap_addStrand, FussCatalan.tangleMap_box, TangleB.relabel_addStrand,
    TangleB.relabel_box, Φ.map_addStrand, (h.planar.2.2.1 n _).1] at this
  rw [this]
  exact (h.planar.2.2.1 n _).2.1

/-- The tangles `E j` go to the Jones projections. -/
theorem coe_map_jonesE {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    (Ψ n (FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] (TangleB.jonesE n j)) : B) =
      ((a * b : ℝ) : ℂ) • e j := by
  rw [h.map_tangleMap, TangleB.relabel_jonesE]
  exact h.planar.2.2.2.1 n j hj hjn

/-- Closing the first string goes to a multiple of the vertical expectation. -/
theorem coe_map_capLeft (n : ℕ) (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] (n + 1)) :
    (Ψ (n + 1) (FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] (TangleB.box x).capLeft) : B) =
      ((a * b : ℝ) : ℂ) • Tower.lexp T e tr 0 (Ψ (n + 1) x : B) := by
  obtain ⟨⟨hJ, hext, -, -⟩, -, -, -, E', E, hE', -, hcap⟩ := h.planar
  rw [h.map_tangleMap, TangleB.relabel_capLeft, TangleB.relabel_box, (hcap n _).1]
  congr 1
  have hx : (Ψ (n + 1) x : B) ∈ relativeCommutant (T 0) (T (n + 1)) := (Ψ (n + 1) x).2
  have hl := Tower.lexp_mem_relativeCommutant hJ.isAlgebraic (Nat.le_add_left 1 n) hx
  refine (hE' (n + 1)).apply_eq_of_forall_tr_mul hx hl fun z hz => ?_
  have hz' := (Tower.mem_relativeCommutant_iff.1 hz).2
  have hzx : z * (Ψ (n + 1) x : B) ∈ relativeCommutant (T 0) (T (n + 1)) :=
    mul_mem ((hE' (n + 1)).le hz) hx
  rw [← Tower.lexp_mul_left hJ.isAlgebraic hz' (Tower.mem_relativeCommutant_iff.1 hx).2]
  exact Tower.tr_lexp_zero_of_isExtremal hJ hext hzx

include h'

/-- Two elements of `FussCatalan` have equal images on one side when they have on the other. -/
theorem map_eq_iff (n : ℕ) (x y : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n) :
    Ψ n x = Ψ n y ↔ Ψ' n x = Ψ' n y := by
  rw [← sub_eq_zero, ← map_sub, h.map_eq_zero_iff, ← h'.map_eq_zero_iff, map_sub, sub_eq_zero]

/-- Two images are carried together to every higher level. -/
theorem exists_map_eq_of_le {n m : ℕ} (hnm : n ≤ m)
    (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n) :
    ∃ y, (Ψ m y : B) = Ψ n x ∧ (Ψ' m y : B') = Ψ' n x := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨x, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨y, hy, hy'⟩ := ih
    exact ⟨_, (h.coe_map_incl m y).trans hy, (h'.coe_map_incl m y).trans hy'⟩

/-- The pairs of images of one element determine each other. -/
theorem coe_eq_iff {n m : ℕ} (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n)
    (y : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] m) :
    (Ψ n x : B) = Ψ m y ↔ (Ψ' n x : B') = Ψ' m y := by
  obtain ⟨x', hx, hx'⟩ := h.exists_map_eq_of_le h' (le_max_left n m) x
  obtain ⟨y', hy, hy'⟩ := h.exists_map_eq_of_le h' (le_max_right n m) y
  rw [← hx, ← hy, ← hx', ← hy']
  exact (Subtype.ext_iff.symm.trans (h.map_eq_iff h' _ x' y')).trans Subtype.ext_iff

/-- **The unions of the relative commutants are isomorphic**, the images of each element
corresponding. -/
theorem exists_starAlgEquiv :
    ∃ θ : Tower.relativeCommutantUnion T ≃⋆ₐ[ℂ] Tower.relativeCommutantUnion T',
      ∀ (n : ℕ) (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n) (z : Tower.relativeCommutantUnion T),
        (z : B) = Ψ n x → (θ z : B') = Ψ' n x := by
  have hT := h.planar.1.1.isAlgebraic
  have hT' := h'.planar.1.1.isAlgebraic
  have hrep : ∀ z : Tower.relativeCommutantUnion T, ∃ (n : ℕ)
      (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n), (Ψ n x : B) = z := fun z => by
    obtain ⟨n, hn⟩ := (Tower.mem_iSup_relativeCommutant_iff hT).1 z.2
    obtain ⟨x, hx⟩ := h.surjective n ⟨z, hn⟩
    exact ⟨n, x, congrArg Subtype.val hx⟩
  choose m r hr using hrep
  let F : Tower.relativeCommutantUnion T → Tower.relativeCommutantUnion T' := fun z =>
    ⟨Ψ' (m z) (r z), Tower.relativeCommutant_le_iSup hT' 0 (m z) (Ψ' (m z) (r z)).2⟩
  have hF : ∀ (n : ℕ) (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n)
      (z : Tower.relativeCommutantUnion T), (z : B) = Ψ n x → (F z : B') = Ψ' n x :=
    fun n x z hz => (h.coe_eq_iff h' (r z) x).1 ((hr z).trans hz)
  -- two elements have representatives on one level
  have hpair : ∀ z w : Tower.relativeCommutantUnion T, ∃ (n : ℕ)
      (x y : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n), (z : B) = Ψ n x ∧ (w : B) = Ψ n y := fun z w => by
    obtain ⟨x, hx, -⟩ := h.exists_map_eq_of_le h' (le_max_left (m z) (m w)) (r z)
    obtain ⟨y, hy, -⟩ := h.exists_map_eq_of_le h' (le_max_right (m z) (m w)) (r w)
    exact ⟨_, x, y, (hx.trans (hr z)).symm, (hy.trans (hr w)).symm⟩
  let f : Tower.relativeCommutantUnion T →⋆ₐ[ℂ] Tower.relativeCommutantUnion T' :=
    { toFun := F
      map_one' := Subtype.ext (by
        rw [hF 0 1 1 (by rw [h.map_one]; rfl), h'.map_one]
        rfl)
      map_mul' := fun z w => Subtype.ext (by
        obtain ⟨n, x, y, hx, hy⟩ := hpair z w
        show (F (z * w) : B') = (F z : B') * F w
        rw [hF n (x * y) (z * w) (by rw [h.map_mul]; exact congrArg₂ (· * ·) hx hy), hF n x z hx,
          hF n y w hy, h'.map_mul]
        rfl)
      map_zero' := Subtype.ext (by
        rw [hF 0 0 0 (by rw [map_zero]; rfl), map_zero]
        rfl)
      map_add' := fun z w => Subtype.ext (by
        obtain ⟨n, x, y, hx, hy⟩ := hpair z w
        show (F (z + w) : B') = (F z : B') + F w
        rw [hF n (x + y) (z + w) (by rw [map_add]; exact congrArg₂ (· + ·) hx hy), hF n x z hx,
          hF n y w hy, map_add]
        rfl)
      commutes' := fun c => Subtype.ext (by
        show (F (algebraMap ℂ _ c) : B') = algebraMap ℂ B' c
        rw [hF 0 (c • 1) _ (by
          rw [map_smul, h.map_one]
          exact Algebra.algebraMap_eq_smul_one c), map_smul, h'.map_one]
        exact (Algebra.algebraMap_eq_smul_one c).symm)
      map_star' := fun z => Subtype.ext (by
        show (F (star z) : B') = star (F z : B')
        rw [hF (m z) (FussCatalan.adjoint _ _ (r z)) (star z) (by
          rw [h.map_adjoint]; exact congrArg star (hr z).symm), h'.map_adjoint]
        rfl) }
  refine ⟨StarAlgEquiv.ofBijective f ⟨fun z w hzw => ?_, fun z => ?_⟩, hF⟩
  · exact Subtype.ext ((hr z).symm.trans (((h.coe_eq_iff h' (r z) (r w)).2
      (congrArg Subtype.val hzw)).trans (hr w)))
  · obtain ⟨n, hn⟩ := (Tower.mem_iSup_relativeCommutant_iff hT').1 z.2
    obtain ⟨x, hx⟩ := h'.surjective n ⟨z, hn⟩
    refine ⟨⟨Ψ n x, Tower.relativeCommutant_le_iSup hT 0 n (Ψ n x).2⟩, Subtype.ext ?_⟩
    exact (hF n x _ rfl).trans (congrArg Subtype.val hx)

omit h' in
/-- Every level of the union is a level of the image. -/
theorem exists_map_eq {n : ℕ} {z : B} (hz : z ∈ relativeCommutant (T 0) (T n)) :
    ∃ x, (Ψ n x : B) = z := by
  obtain ⟨x, hx⟩ := h.surjective n ⟨z, hz⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- The correspondence keeps the first two rows, the Jones projections and the first vertical
expectation. -/
theorem rows_of_corresponds
    {θ : Tower.relativeCommutantUnion T ≃⋆ₐ[ℂ] Tower.relativeCommutantUnion T'}
    (hθ : ∀ (n : ℕ) (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n)
      (z : Tower.relativeCommutantUnion T), (z : B) = Ψ n x → (θ z : B') = Ψ' n x) :
    (∀ j (z : Tower.relativeCommutantUnion T), (z : B) ∈ relativeCommutant (T 0) (T j) →
      (θ z : B') ∈ relativeCommutant (T' 0) (T' j) ∧
        ∀ z' : Tower.relativeCommutantUnion T, (z' : B) = Tower.lexp T e tr 0 (z : B) →
          (θ z' : B') = Tower.lexp T' e' tr' 0 (θ z : B')) ∧
    (∀ j (z : Tower.relativeCommutantUnion T), (z : B) ∈ relativeCommutant (T 1) (T j) →
      (θ z : B') ∈ relativeCommutant (T' 1) (T' j)) ∧
    ∀ j (z : Tower.relativeCommutantUnion T), (z : B) = e j → (θ z : B') = e' j := by
  have hJ := h.planar.1.1
  have hJ' := h'.planar.1.1
  have hT := hJ.isAlgebraic
  have hT' := hJ'.isAlgebraic
  have hab : ((a * b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.planar.1.2.2.1.ne'
  -- the first vertical expectation, on a level above the bottom one
  have hcap : ∀ (j : ℕ) (z z' : Tower.relativeCommutantUnion T),
      (z : B) ∈ relativeCommutant (T 0) (T (j + 1)) →
      (z' : B) = Tower.lexp T e tr 0 (z : B) →
      (θ z' : B') = Tower.lexp T' e' tr' 0 (θ z : B') := by
    intro j z z' hz hz'
    obtain ⟨x, hx⟩ := h.exists_map_eq hz
    have hc := h.coe_map_capLeft j x
    have hc' := h'.coe_map_capLeft j x
    have hs : (z' : B) = (Ψ (j + 1) (((a * b : ℝ) : ℂ)⁻¹ •
        FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] (TangleB.box x).capLeft) : B) := by
      rw [map_smul]
      show _ = ((a * b : ℝ) : ℂ)⁻¹ • (Ψ (j + 1) _ : B)
      rw [hc, inv_smul_smul₀ hab, hz', hx]
    rw [hθ _ _ _ hs, hθ _ x z hx.symm, map_smul]
    show ((a * b : ℝ) : ℂ)⁻¹ • (Ψ' (j + 1) _ : B') = _
    rw [hc', inv_smul_smul₀ hab]
  have hrow0 : ∀ j (z : Tower.relativeCommutantUnion T), (z : B) ∈ relativeCommutant (T 0) (T j) →
      (θ z : B') ∈ relativeCommutant (T' 0) (T' j) := fun j z hz => by
    obtain ⟨x, hx⟩ := h.exists_map_eq hz
    rw [hθ j x z hx.symm]
    exact (Ψ' j x).2
  refine ⟨fun j z hz => ⟨hrow0 j z hz, fun z' hz' => hcap j z z'
    (Tower.mem_relativeCommutant_of_le le_rfl (hT.mono j) hz) hz'⟩, fun j z hz => ?_,
    fun j z hz => ?_⟩
  · rcases j with _ | j
    · obtain ⟨c, hc⟩ := Tower.exists_eq_smul_one_of_mem_relativeCommutant hJ (Nat.zero_le 1) hz
      obtain rfl : z = c • 1 := Subtype.ext hc
      rw [map_smul, _root_.map_one]
      exact (relativeCommutant (T' 1) (T' 0)).smul_mem (one_mem _) c
    · have hz0 : (z : B) ∈ relativeCommutant (T 0) (T (j + 1)) :=
        Tower.mem_relativeCommutant_of_le (hT.mono 0) le_rfl hz
      have hfix := Tower.lexp_of_comm hT (i := 0) (Tower.mem_relativeCommutant_iff.1 hz).2
      rw [hcap j z z hz0 hfix.symm]
      exact Tower.lexp_mem_relativeCommutant hT' (Nat.le_add_left 1 j) (hrow0 _ z hz0)
  · rcases j with _ | j
    · obtain rfl : z = 0 := Subtype.ext (hz.trans hT.e_zero)
      rw [map_zero, hT'.e_zero]
      rfl
    · have he := h.coe_map_jonesE (n := j + 2) (j := j + 1) j.succ_pos (by omega)
      have he' := h'.coe_map_jonesE (n := j + 2) (j := j + 1) j.succ_pos (by omega)
      have hs : (z : B) = (Ψ (j + 2) (((a * b : ℝ) : ℂ)⁻¹ •
          FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] (TangleB.jonesE (j + 2) (j + 1))) : B) := by
        rw [map_smul]
        show _ = ((a * b : ℝ) : ℂ)⁻¹ • (Ψ (j + 2) _ : B)
        rw [he, inv_smul_smul₀ hab, hz]
      rw [hθ _ _ _ hs, map_smul]
      show ((a * b : ℝ) : ℂ)⁻¹ • (Ψ' (j + 2) _ : B') = _
      rw [he', inv_smul_smul₀ hab]

/-- **Universality.** The lattices of relative commutants are isomorphic. -/
theorem isomorphic_lattice :
    (Tower.lattice h.planar.1.1).Isomorphic (Tower.lattice h'.planar.1.1) := by
  obtain ⟨θ, hθ⟩ := h.exists_starAlgEquiv h'
  obtain ⟨h0, h1, he⟩ := h.rows_of_corresponds h' hθ
  have hsymm : ∀ (n : ℕ) (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n)
      (z : Tower.relativeCommutantUnion T'), (z : B') = Ψ' n x → (θ.symm z : B) = Ψ n x := by
    intro n x z hz
    obtain ⟨w, rfl⟩ : ∃ w, θ w = z := ⟨θ.symm z, θ.apply_symm_apply z⟩
    rw [θ.symm_apply_apply]
    let v : Tower.relativeCommutantUnion T :=
      ⟨Ψ n x, Tower.relativeCommutant_le_iSup h.planar.1.1.isAlgebraic 0 n (Ψ n x).2⟩
    exact congrArg Subtype.val (θ.injective
      (Subtype.ext (hz.trans (hθ n x v rfl).symm)) : w = v)
  obtain ⟨g0, g1, -⟩ := h'.rows_of_corresponds h hsymm
  refine isomorphic_of_rows θ (fun j z => ⟨fun hz => (h0 j z hz).1, fun hz => ?_⟩)
    (fun j z => ⟨h1 j z, fun hz => ?_⟩) (fun j => Subtype.ext (he j _ rfl)) fun j z hz => ?_
  · have := (g0 j _ hz).1
    rwa [θ.symm_apply_apply] at this
  · have := g1 j _ hz
    rwa [θ.symm_apply_apply] at this
  · rw [CommutingSquareLattice.el_eq _ hz,
      CommutingSquareLattice.el_eq _ ((h0 j z hz).1 : θ z ∈ (Tower.lattice h'.planar.1.1).alg 0 j)]
    exact Subtype.ext ((h0 j z hz).2 _ rfl)

end IsFussCatalanImage

end FarTopology.Subfactor.FreeComposition
