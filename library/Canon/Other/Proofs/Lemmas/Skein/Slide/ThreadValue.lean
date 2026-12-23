import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading

/-!
# The brackets of threaded links in space

The bracket at `A` of a framed link in space with a polynomial threaded on each component: the
brackets of its parallel copies, weighted by the coefficients. It is the bracket form at the
threaded skein and is linear in the polynomial on each component.
-/

noncomputable section

open scoped Manifold

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The bracket of a framed link in space with the polynomial `P c` threaded on component `c`. -/
def threadValue (L : FramedLink (𝓡 3) E3) (P : Fin L.numComponents → Polynomial R) : R :=
  ∑ i ∈ Fintype.piFinset fun c => (P c).support,
    (∏ c, (P c).coeff (i c)) * linkValue A (L.parallel i)

/-- The bracket form takes the threaded skein of a link to its threaded bracket. -/
theorem spaceBracket_threadEach (L : FramedLink (𝓡 3) E3)
    (P : Fin L.numComponents → Polynomial R) :
    spaceBracket A (SkeinModule.threadEach (standardOrientation 3) A L P) = threadValue A L P := by
  rw [SkeinModule.threadEach, map_sum, threadValue]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, spaceBracket_mk, smul_eq_mul]

/-- The sum may run over any exponents that include those of the polynomials. -/
theorem threadValue_eq_sum_of_subset (L : FramedLink (𝓡 3) E3)
    (P : Fin L.numComponents → Polynomial R) {s : Fin L.numComponents → Finset ℕ}
    (hs : ∀ c, (P c).support ⊆ s c) :
    threadValue A L P =
      ∑ i ∈ Fintype.piFinset s, (∏ c, (P c).coeff (i c)) * linkValue A (L.parallel i) := by
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ hs) fun i hi hn => ?_
  simp only [Fintype.mem_piFinset, Polynomial.mem_support_iff, not_forall, not_not] at hn
  obtain ⟨c, hc⟩ := hn
  rw [Finset.prod_eq_zero (Finset.mem_univ c) hc, zero_mul]

/-- Any choice of parallel copies computes the value. -/
theorem threadValue_eq_sum {L : FramedLink (𝓡 3) E3} (P : Fin L.numComponents → Polynomial R)
    {C : (Fin L.numComponents → ℕ) → FramedLink (𝓡 3) E3}
    (hC : ∀ i ∈ Fintype.piFinset fun c => (P c).support, L.IsParallelCopies i (C i)) :
    threadValue A L P = ∑ i ∈ Fintype.piFinset fun c => (P c).support,
      (∏ c, (P c).coeff (i c)) * linkValue A (C i) :=
  Finset.sum_congr rfl fun i hi => congrArg _
    (linkValue_eq_of_isIsotopic A ((L.isParallelCopies_parallel i).isIsotopic (hC i hi)))

/-- Threading `X` on every component gives the bracket of the link. -/
theorem threadValue_X [Nontrivial R] (L : FramedLink (𝓡 3) E3) :
    threadValue A L (fun _ => Polynomial.X) = linkValue A L := by
  have hs : (Fintype.piFinset fun _ : Fin L.numComponents => (Polynomial.X : Polynomial R).support)
      = {fun _ => 1} := by
    rw [Polynomial.support_X]
    ext i
    simp [funext_iff]
  rw [threadValue_eq_sum A _ (C := fun i => if i = fun _ => 1 then L else L.parallel i), hs,
    Finset.sum_singleton]
  · simp
  · intro i _
    split_ifs with h
    · exact h ▸ L.isParallelCopies_one_self
    · exact L.isParallelCopies_parallel i

/-- The threaded bracket is linear in the polynomial on each component. -/
theorem threadValue_sum (L : FramedLink (𝓡 3) E3) {ι : Type*} [Fintype ι]
    (w : Fin L.numComponents → ι → R) (Q : Fin L.numComponents → ι → Polynomial R) :
    threadValue A L (fun c => ∑ a, w c a • Q c a) =
      ∑ f : Fin L.numComponents → ι,
        (∏ c, w c (f c)) * threadValue A L fun c => Q c (f c) := by
  classical
  let s : Fin L.numComponents → Finset ℕ := fun c =>
    (∑ a, w c a • Q c a).support ∪ Finset.univ.biUnion fun a => (Q c a).support
  have hQ : ∀ f : Fin L.numComponents → ι, (threadValue A L fun c => Q c (f c)) =
      ∑ i ∈ Fintype.piFinset s, (∏ c, (Q c (f c)).coeff (i c)) * linkValue A (L.parallel i) :=
    fun f => threadValue_eq_sum_of_subset A L _ fun c => (Finset.subset_biUnion_of_mem
      (fun a => (Q c a).support) (Finset.mem_univ (f c))).trans Finset.subset_union_right
  rw [threadValue_eq_sum_of_subset A L _ (s := s) fun c => Finset.subset_union_left]
  simp only [hQ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul, Fintype.prod_sum,
    Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]

end Canon.Skein.SpaceBracket
