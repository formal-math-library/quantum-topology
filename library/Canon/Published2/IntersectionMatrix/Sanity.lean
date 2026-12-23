import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Published2.IntersectionMatrix
import Canon.Skein.Surface.IntersectionForm.Sanity

/-!
# Tests for the intersection matrix

* For loops on a closed surface the entries are the values of the intersection form on their
  homology classes, and for the circles of a Heegaard diagram on a Riemann surface they are the
  algebraic intersection numbers of the library.
* When the two families change places, the matrix becomes minus its transpose.
* The diagram of genus one in which the two circles cross `p` times in the same direction, which
  belongs to a lens space with `p` elements in its first homology, has the determinant `p`.
-/

namespace Published2.IntersectionMatrixTest

open FiniteTypeSurface Set

variable {X ι κ : Type*} [Fintype X] [DecidableEq ι] [DecidableEq κ] (a : X → ι) (b : X → κ)
  (v w : X → ℂ)

/-- The entries are sums of signs. -/
theorem intersectionMatrix_apply (i : ι) (j : κ) :
    intersectionMatrix a b v w i j = ∑ x with a x = i ∧ b x = j, crossingSign (v x) (w x) := by
  simp only [intersectionMatrix, Matrix.sum_apply, Matrix.single_apply, Finset.sum_filter]

/-- The sum of the signs over the common points of two curves of the families. -/
theorem intersectionMatrix_eq_finsum {A B S : Type*} {α : ι → A → S} {β : κ → B → S} {s : X → A}
    {t : X → B} (hinj : Function.Injective fun x => (a x, b x, s x, t x))
    (hX : ∀ i j p q, α i p = β j q ↔ ∃ x, a x = i ∧ b x = j ∧ s x = p ∧ t x = q)
    {f : ι → A → ℂ} {g : κ → B → ℂ} (i : ι) (j : κ) :
    intersectionMatrix a b (fun x => f (a x) (s x)) (fun x => g (b x) (t x)) i j =
      ∑ᶠ p ∈ {p : A × B | α i p.1 = β j p.2}, crossingSign (f i p.1) (g j p.2) := by
  rw [intersectionMatrix_apply, ← finsum_mem_coe_finset]
  refine finsum_mem_eq_of_bijOn (fun x => (s x, t x)) ⟨?_, ?_, ?_⟩ ?_
  · intro x hx
    obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hx
    exact (hX _ _ _ _).2 ⟨x, rfl, rfl, rfl, rfl⟩
  · intro x hx y hy e
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hy
    exact hinj (Prod.ext (h1.trans h3.symm) (Prod.ext (h2.trans h4.symm) e))
  · rintro ⟨p, q⟩ hpq
    obtain ⟨x, h1, h2, h3, h4⟩ := (hX _ _ _ _).1 hpq
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, h1, h2⟩, Prod.ext h3 h4⟩
  · intro x hx
    obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hx
    rfl

/-- For loops on a closed surface, possibly with punctures, the entries are the values of the
intersection form on their homology classes. -/
theorem intersectionMatrix_eq_intersectionForm {n : ℕ} {V : Finset (ClosedSurface n)}
    (α : ι → C(Circle, FiniteTypeSurface n V)) (β : κ → C(Circle, FiniteTypeSurface n V))
    {s t : X → Circle} (hinj : Function.Injective fun x => (a x, b x, s x, t x))
    (hX : ∀ i j p q, α i p = β j q ↔ ∃ x, a x = i ∧ b x = j ∧ s x = p ∧ t x = q)
    {f : ι → Circle → ℂ} {g : κ → Circle → ℂ}
    (hfg : ∀ i j p q, α i p = β j q → HasCellVelocity (α i) p (f i p) ∧
      HasCellVelocity (β j) q (g j q) ∧ crossingSign (f i p) (g j q) ≠ 0) (i : ι) (j : κ) :
    intersectionMatrix a b (fun x => f (a x) (s x)) (fun x => g (b x) (t x)) i j =
      intersectionForm n V (loopClass ℤ (α i)) (loopClass ℤ (β j)) := by
  have hfin : {p : Circle × Circle | α i p.1 = β j p.2}.Finite :=
    (Set.finite_range fun x => (s x, t x)).subset fun p hp => by
      obtain ⟨x, -, -, h3, h4⟩ := (hX _ _ _ _).1 hp
      exact ⟨x, Prod.ext h3 h4⟩
  rw [intersectionMatrix_eq_finsum a b hinj hX]
  exact (IntersectionFormSanity.algebraicIntersection_eq_of_isSignedCount ⟨f i, g j, hfg i j, hfin, rfl⟩).symm

/-- For the circles of a Heegaard diagram on a Riemann surface the entries are their algebraic
intersection numbers. -/
theorem intersectionMatrix_eq_algebraicIntersection {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] (α : ι → Circle → S) (β : κ → Circle → S) {s t : X → Circle}
    (hinj : Function.Injective fun x => (a x, b x, s x, t x))
    (hX : ∀ i j p q, α i p = β j q ↔ ∃ x, a x = i ∧ b x = j ∧ s x = p ∧ t x = q) (i : ι) (j : κ) :
    intersectionMatrix a b (fun x => HeegaardFloer.velocity (α (a x)) (s x))
        (fun x => HeegaardFloer.velocity (β (b x)) (t x)) i j =
      FloerAnalysis.algebraicIntersection (α i) (β j) := by
  rw [intersectionMatrix_eq_finsum a b (f := fun i => HeegaardFloer.velocity (α i))
    (g := fun j => HeegaardFloer.velocity (β j)) hinj hX, FloerAnalysis.algebraicIntersection]
  refine finsum_congr fun p => finsum_congr fun _ => ?_
  simp [FloerAnalysis.crossingSign, crossingSign, Complex.mul_im, sub_eq_add_neg]

/-- When the families change places, the matrix is transposed and changes its sign. -/
theorem intersectionMatrix_swap :
    intersectionMatrix b a w v = -(intersectionMatrix a b v w).transpose := by
  ext j i
  rw [Matrix.neg_apply, Matrix.transpose_apply, intersectionMatrix_apply, intersectionMatrix_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (Finset.filter_congr fun x _ => and_comm) fun x _ => ?_
  rw [crossingSign, crossingSign, ← SignType.coe_neg, ← Left.sign_neg]
  congr 2
  ring

/-- Two circles that cross `p` times in the same direction have the determinant `p`, the order of
the first homology of a lens space. -/
theorem det_lensSpace (p : ℕ) :
    (intersectionMatrix (fun _ : Fin p => (0 : Fin 1)) (fun _ => (0 : Fin 1)) (fun _ => 1)
      fun _ => Complex.I).det = p := by
  rw [Matrix.det_fin_one, intersectionMatrix_apply]
  simp [crossingSign]

/-- Two crossings of the same curves in opposite directions cancel. -/
theorem intersectionMatrix_cancel :
    intersectionMatrix (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => (0 : Fin 1)) (fun _ => 1)
      ![Complex.I, -Complex.I] = 0 := by
  ext i j
  rw [intersectionMatrix_apply]
  simp [crossingSign, Fin.sum_univ_two, Subsingleton.elim i 0, Subsingleton.elim j 0]

end Published2.IntersectionMatrixTest
