import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.Published3.Homfly.SkeinShift

/-!
# Tests for the inclusions of skein algebras of braids

Values on braids and on generators, blocks of blocks, disjoint blocks, injectivity, and the
agreement with the tower of Hecke algebras.
-/

namespace Published3.Homfly.SkeinShiftSanity

open _root_.Homfly _root_.Braid

section Ring

variable {R : Type*} [CommRing R] (t x : R) {k l m N : ℕ}

/-- Two algebra homomorphisms on the skein algebra are equal when they agree on the generators. -/
theorem hom_ext {A : Type*} [Ring A] [Algebra R A] {f g : SkeinAlgebra R t x k →ₐ[R] A}
    (h : ∀ i : Fin (k - 1), f (SkeinAlgebra.ofBraid t x (BraidGroup.σ i)) =
      g (SkeinAlgebra.ofBraid t x (BraidGroup.σ i))) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply (MonoidAlgebra.lift R A (BraidGroup k)).symm.injective
  exact BraidGroup.monoidHom_ext h

/-- The class of a braid goes to the class of the braid on the strands of the block. -/
theorem skeinShift_ofBraid (o : ℕ) (h : o + k ≤ N) (β : BraidGroup k) :
    skeinShift t x o h (SkeinAlgebra.ofBraid t x β) =
      SkeinAlgebra.ofBraid t x (Braid.shift o h β) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (MonoidAlgebra.lift_of _ _)

/-- The index of a generator is raised by `o`. -/
theorem skeinShift_σ (o : ℕ) (h : o + k ≤ N) (i : Fin (k - 1)) :
    skeinShift t x o h (SkeinAlgebra.ofBraid t x (BraidGroup.σ i)) =
      SkeinAlgebra.ofBraid t x (BraidGroup.σ ⟨o + i.val, by omega⟩) :=
  (skeinShift_ofBraid t x o h _).trans
    (congrArg (SkeinAlgebra.ofBraid t x) (BraidGroup.shiftHom_σ o h i))

/-- With all strands in the block nothing changes. -/
theorem skeinShift_zero (h : 0 + k ≤ k) : skeinShift t x 0 h = AlgHom.id R _ :=
  hom_ext t x fun i => (skeinShift_σ t x 0 h i).trans
    (congrArg (fun j => SkeinAlgebra.ofBraid t x (BraidGroup.σ j)) (Fin.ext (Nat.zero_add _)))

/-- A block of a block is a block. -/
theorem skeinShift_skeinShift {o p : ℕ} (h : o + k ≤ m) (h' : p + m ≤ N)
    (y : SkeinAlgebra R t x k) :
    skeinShift t x p h' (skeinShift t x o h y) = skeinShift t x (p + o) (by omega) y := by
  have e : (skeinShift t x p h').comp (skeinShift t x o h) =
      skeinShift t x (p + o) (by omega : p + o + k ≤ N) := hom_ext t x fun i => by
    simp only [AlgHom.comp_apply, skeinShift_σ, Nat.add_assoc]
  exact DFunLike.congr_fun e y

/-- The skein algebra is spanned by the classes of braids. -/
theorem span_ofBraid : Submodule.span R (Set.range (SkeinAlgebra.ofBraid t x (k := k))) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective R (skeinRel R t x k) y
  induction u using MonoidAlgebra.induction_on with
  | of β => exact Submodule.subset_span ⟨β, rfl⟩
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- Elements on disjoint blocks of strands commute. -/
theorem commute_skeinShift {o p : ℕ} (h : o + k ≤ N) (h' : p + l ≤ N) (hop : o + k ≤ p)
    (y : SkeinAlgebra R t x k) (z : SkeinAlgebra R t x l) :
    Commute (skeinShift t x o h y) (skeinShift t x p h' z) := by
  have hy : y ∈ Submodule.span R (Set.range (SkeinAlgebra.ofBraid t x (k := k))) := by
    rw [span_ofBraid]; trivial
  have hz : z ∈ Submodule.span R (Set.range (SkeinAlgebra.ofBraid t x (k := l))) := by
    rw [span_ofBraid]; trivial
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add a b _ _ ha hb => rw [map_add]; exact ha.add_left hb
  | smul c a _ ha => rw [map_smul]; exact ha.smul_left c
  | mem a ha =>
    obtain ⟨α, rfl⟩ := ha
    induction hz using Submodule.span_induction with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add a b _ _ ha hb => rw [map_add]; exact ha.add_right hb
    | smul c a _ ha => rw [map_smul]; exact ha.smul_right c
    | mem b hb =>
      obtain ⟨β, rfl⟩ := hb
      rw [skeinShift_ofBraid, skeinShift_ofBraid]
      exact (commute_shiftHom h h' hop α β).map _

/-- Two blocks of `k` strands in `N = o + k` strands are carried into one another by the crossing
of a band of `k` strands with a band of `o` strands. -/
theorem skeinShift_mul_blockCrossing (o : ℕ) (y : SkeinAlgebra R t x k) :
    skeinShift t x o (Nat.add_comm o k).le y * SkeinAlgebra.ofBraid t x (blockCrossing k o) =
      SkeinAlgebra.ofBraid t x (blockCrossing k o) *
        skeinShift t x 0 ((Nat.zero_add k).trans_le (Nat.le_add_right k o)) y := by
  have hy : y ∈ Submodule.span R (Set.range (SkeinAlgebra.ofBraid t x (k := k))) := by
    rw [span_ofBraid]; trivial
  induction hy using Submodule.span_induction with
  | zero => simp only [map_zero, zero_mul, mul_zero]
  | add a b _ _ ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | smul c a _ ha => simp only [map_smul, smul_mul_assoc, mul_smul_comm, ha]
  | mem a ha =>
    obtain ⟨α, rfl⟩ := ha
    rw [skeinShift_ofBraid, skeinShift_ofBraid, ← map_mul, ← map_mul]
    exact congrArg _ (BraidGroup.shiftHom_mul_blockCrossing k o α)

end Ring

section Field

variable {K : Type*} [Field K] {t : K} (ht : t ≠ 0) (x : K) {k N : ℕ}

include ht

/-- On the first strands it is the standard map of the tower of Hecke algebras. -/
theorem skeinShift_zero_heckeEquiv (c : K) (hc : c ≠ 0) (a b : K) (ha : a * t = c * x)
    (hb : b * (t * t) = c * c) (h : 0 + k ≤ N) (y : HeckeAlgebraB K a b k) :
    skeinShift t x 0 h (SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb k y) =
      SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb N
        (HeckeAlgebraB.incl a b ((Nat.zero_add k).ge.trans h) y) := by
  have e : (skeinShift t x 0 h).comp (SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb k).toAlgHom =
      (SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb N).toAlgHom.comp
        (HeckeAlgebraB.incl a b ((Nat.zero_add k).ge.trans h)) :=
    HeckeAlgebraB.algHom_ext a b fun i => by
      show skeinShift t x 0 h (SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb k _) =
        SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb N (HeckeAlgebraB.incl a b _ _)
      rw [HeckeAlgebraB.incl_T, SkeinAlgebra.heckeEquiv_T, SkeinAlgebra.heckeEquiv_T, map_smul,
        skeinShift_σ]
      exact congrArg (fun j => c • SkeinAlgebra.ofBraid t x (BraidGroup.σ j))
        (Fin.ext (Nat.zero_add i.val))
  exact DFunLike.congr_fun e y

/-- It is an inclusion. -/
theorem skeinShift_injective (o : ℕ) (h : o + k ≤ N) :
    Function.Injective (skeinShift t x (k := k) o h) := by
  have h0 : ∀ {k N : ℕ} (h : 0 + k ≤ N), Function.Injective (skeinShift t x (k := k) 0 h) := by
    intro k N h y z e
    have ha : x * t⁻¹ * t = 1 * x := by rw [mul_assoc, inv_mul_cancel₀ ht, mul_one, one_mul]
    have hb : t⁻¹ * t⁻¹ * (t * t) = 1 * 1 := by
      rw [mul_mul_mul_comm, inv_mul_cancel₀ ht, one_mul]
    obtain ⟨y, rfl⟩ := (SkeinAlgebra.heckeEquiv t x ht 1 one_ne_zero _ _ ha hb k).surjective y
    obtain ⟨z, rfl⟩ := (SkeinAlgebra.heckeEquiv t x ht 1 one_ne_zero _ _ ha hb k).surjective z
    rw [skeinShift_zero_heckeEquiv, skeinShift_zero_heckeEquiv] at e
    rw [HeckeAlgebraB.incl_injective _ _ _ ((AlgEquiv.injective _) e)]
  intro y z e
  have h' : 0 + (k + o) ≤ N := by omega
  have key : ∀ y : SkeinAlgebra K t x k, skeinShift t x o h y =
      skeinShift t x 0 h' (skeinShift t x o (Nat.add_comm o k).le y) := fun y => by
    rw [skeinShift_skeinShift]
    simp only [Nat.zero_add]
  rw [key, key] at e
  have e2 := congrArg (· * SkeinAlgebra.ofBraid t x (blockCrossing k o)) (h0 h' e)
  simp only [skeinShift_mul_blockCrossing] at e2
  have u : IsUnit (SkeinAlgebra.ofBraid t x (blockCrossing k o)) :=
    (Group.isUnit _).map (SkeinAlgebra.ofBraid t x)
  exact h0 _ (u.mul_left_cancel e2)

/-- The two inclusions of `H_2` in `H_3` are different. -/
theorem skeinShift_one_ne_skeinShift_zero :
    skeinShift t x (k := 2) (N := 3) 1 le_rfl ≠ skeinShift t x (k := 2) (N := 3) 0 (by omega) :=
  fun e => SkeinAlgebra.ofBraid_σ_zero_ne_σ_one t x ht <| by
    have h := DFunLike.congr_fun e (SkeinAlgebra.ofBraid t x (BraidGroup.σ 0))
    rw [skeinShift_σ, skeinShift_σ] at h
    exact h.symm

end Field

end Published3.Homfly.SkeinShiftSanity
