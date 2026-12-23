import Canon.Other.Proofs.Lemmas.Skein.Tubular.Bands

/-!
# Threading exists, is unique and is invariant under isotopy

A polynomial may be threaded along every framed link, and the skein obtained only depends on the
isotopy class of the link. The same holds with a polynomial for each component, which allows
components that are left untouched.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

namespace FramedLink

omit [FiniteDimensional ℝ E] in
/-- A choice of parallel copies of a framed link. -/
def parallel (K : FramedLink I M) (i : Fin K.numComponents → ℕ) : FramedLink I M :=
  (K.exists_isParallelCopies i).choose

omit [FiniteDimensional ℝ E] in
/-- The chosen parallel copies are parallel copies. -/
theorem isParallelCopies_parallel (K : FramedLink I M) (i : Fin K.numComponents → ℕ) :
    K.IsParallelCopies i (K.parallel i) :=
  (K.exists_isParallelCopies i).choose_spec

omit [FiniteDimensional ℝ E] in
/-- A link is the parallel copy of multiplicity one of itself. -/
theorem isParallelCopies_one_self (K : FramedLink I M) : K.IsParallelCopies (fun _ => 1) K := by
  obtain ⟨e, δ, hδ, he, hd, hK⟩ := K.exists_bands
  exact ⟨e, δ, he, hd, hK, (Equiv.sigmaUnique _ fun _ => Fin 1).symm, fun _ => 0,
    fun j j' h _ => h, fun _ => by rwa [abs_zero], fun j t => hK j t⟩

end FramedLink

namespace SkeinModule

variable (o A) in
/-- The skein threading the polynomial `P c` along each component `c` of a framed link. -/
def threadEach (K : FramedLink I M) (P : Fin K.numComponents → Polynomial R) :
    SkeinModule o R A :=
  ∑ i ∈ Fintype.piFinset fun c => (P c).support,
    (∏ c, (P c).coeff (i c)) • mk o R A (K.parallel i)

/-- Threading one polynomial along every component has exactly the value `threadEach`. -/
theorem isThreading_iff_eq_threadEach {K : FramedLink I M} {P : Polynomial R}
    {x : SkeinModule o R A} :
    IsThreading o A P K x ↔ x = threadEach o A K fun _ => P := by
  have h : IsThreading o A P K (threadEach o A K fun _ => P) :=
    ⟨K.parallel, K.isParallelCopies_parallel, rfl⟩
  exact ⟨fun hx => hx.unique h, fun e => e ▸ h⟩

/-- A polynomial may be threaded along every framed link, with exactly one value. -/
theorem existsUnique_isThreading (o : ManifoldOrientation I M) (A : Rˣ) (P : Polynomial R)
    (K : FramedLink I M) : ∃! x, IsThreading o A P K x :=
  ⟨_, isThreading_iff_eq_threadEach.2 rfl, fun _ => isThreading_iff_eq_threadEach.1⟩

/-- Any choice of parallel copies computes `threadEach`. -/
theorem threadEach_eq_sum {K : FramedLink I M} (P : Fin K.numComponents → Polynomial R)
    {L : (Fin K.numComponents → ℕ) → FramedLink I M}
    (hL : ∀ i ∈ Fintype.piFinset fun c => (P c).support, K.IsParallelCopies i (L i)) :
    threadEach o A K P = ∑ i ∈ Fintype.piFinset fun c => (P c).support,
      (∏ c, (P c).coeff (i c)) • mk o R A (L i) :=
  Finset.sum_congr rfl fun i hi =>
    congrArg _ (mk_eq_mk_of_isIsotopic ((K.isParallelCopies_parallel i).isIsotopic (hL i hi)))

/-- Threading `X` along every component gives the class of the link. -/
theorem threadEach_X [Nontrivial R] (K : FramedLink I M) :
    threadEach o A K (fun _ => Polynomial.X) = mk o R A K := by
  have hs : (Fintype.piFinset fun _ : Fin K.numComponents => (Polynomial.X : Polynomial R).support)
      = {fun _ => 1} := by
    rw [Polynomial.support_X]
    ext i
    simp [funext_iff]
  rw [threadEach, hs, Finset.sum_singleton]
  simp only [Polynomial.coeff_X_one, Finset.prod_const_one, one_smul]
  exact mk_eq_mk_of_isIsotopic
    ((K.isParallelCopies_parallel _).isIsotopic K.isParallelCopies_one_self)

/-- Links joined by one step of isotopy have the same threaded skeins. -/
theorem threadEach_of_isotopyStep {K K' : FramedLink I M} (h : FramedLink.IsotopyStep K K') :
    ∃ e : Fin K.numComponents ≃ Fin K'.numComponents, ∀ P : Fin K.numComponents → Polynomial R,
      threadEach o A K' (P ∘ e.symm) = threadEach o A K P := by
  obtain ⟨e, he⟩ := h.parallelCopies
  refine ⟨e, fun P => (Finset.sum_equiv (e.arrowCongr (Equiv.refl ℕ)) (fun i => ?_) fun i _ => ?_
    ).symm⟩
  · simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
      id_eq]
    exact ⟨fun hi c => hi _, fun hi c => by simpa using hi (e c)⟩
  · rw [show e.arrowCongr (Equiv.refl ℕ) i = i ∘ e.symm from rfl]
    congr 1
    · exact (Equiv.prod_comp e.symm fun c => (P c).coeff (i c)).symm
    · exact mk_eq_mk_of_isIsotopic
        (he i _ _ (K.isParallelCopies_parallel i) (K'.isParallelCopies_parallel _))

/-- Isotopic links have the same threaded skeins, the colours carried along. -/
theorem exists_equiv_threadEach_of_isIsotopic {K K' : FramedLink I M} (h : K.IsIsotopic K') :
    ∃ e : Fin K.numComponents ≃ Fin K'.numComponents, ∀ P : Fin K.numComponents → Polynomial R,
      threadEach o A K' (P ∘ e.symm) = threadEach o A K P := by
  induction h with
  | rel x y hxy => exact threadEach_of_isotopyStep hxy
  | refl x => exact ⟨Equiv.refl _, fun P => rfl⟩
  | symm x y _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.symm, fun P => ?_⟩
    rw [← he (P ∘ e.symm.symm)]
    simp [Function.comp_assoc]
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨e₁, h₁⟩ := ih₁
    obtain ⟨e₂, h₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun P => (h₂ (P ∘ e₁.symm)).trans (h₁ P)⟩

/-- Isotopic links have the same skeins threading a polynomial along them. -/
theorem threadEach_eq_of_isIsotopic {K K' : FramedLink I M} (h : K.IsIsotopic K')
    (P : Polynomial R) :
    threadEach o A K (fun _ => P) = threadEach o A K' fun _ => P :=
  let ⟨_, he⟩ := exists_equiv_threadEach_of_isIsotopic (o := o) (R := R) (A := A) h
  (he fun _ => P).symm

/-- A skein threads a polynomial along one of two isotopic links if and only if along the other. -/
theorem isThreading_congr {K K' : FramedLink I M} (h : K.IsIsotopic K') {P : Polynomial R}
    {x : SkeinModule o R A} : IsThreading o A P K x ↔ IsThreading o A P K' x := by
  rw [isThreading_iff_eq_threadEach, isThreading_iff_eq_threadEach, threadEach_eq_of_isIsotopic h]

end SkeinModule

end Canon

end
