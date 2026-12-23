import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.HighestVector.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootRepresentation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanPart

/-!
# The scalar of a central element on a highest weight module

An element of `U_√ℏ` has, at a highest weight vector, the diagonal entry given by the Cartan part
of its PBW expansion. A central element acts by this scalar, which for an element of the core
subalgebra is the value of the Cartan part at the weight.

## Main statements

* `Canon.FormalQuantumGroup.rootEntry_eq_mapAlgHom_cartanPart`: the entry, from any expansion.
* `Canon.FormalQuantumGroup.rootEntry_eq_cartanEval_cartanPart`: the entry, from rescaled monomials.
* `Canon.FormalQuantumGroup.rootHom_eq_scalarSeries`: the action of a central element.
-/

noncomputable section

open PowerSeries

namespace Canon.FormalQuantumGroup

/-- A family supported on the image of an injective map has the sum of its restriction. -/
theorem hasAdicSum_comp_of_injective {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {t : R} {f : ι → M} {x : M} (hf : HasAdicSum t f x) {e : κ → ι} (he : Function.Injective e)
    (h0 : ∀ i, i ∉ Set.range e → f i = 0) : HasAdicSum t (f ∘ e) x := fun N ↦ by
  classical
  obtain ⟨s, hs⟩ := hf N
  refine ⟨s.preimage e he.injOn, fun s' h' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs (s ∪ s'.image e) Finset.subset_union_left
  refine ⟨y, ?_⟩
  rw [← hy, ← Finset.sum_subset (s₁ := s'.image e) Finset.subset_union_right fun i hi hi' ↦ ?_,
    Finset.sum_image he.injOn]
  · rfl
  · refine h0 i fun ⟨j, hj⟩ ↦ hi' ?_
    rcases Finset.mem_union.1 hi with h | h
    · exact Finset.mem_image.2 ⟨j, h' (Finset.mem_preimage.2 (hj ▸ h)), hj⟩
    · exact h

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {c₀ : k} {d : I → kˣ} {w : List I} {n : ℕ} {Λ : LatticeRep D c₀ d n}
  {top : Fin n} {l : I → ℤ}

/-- The diagonal entry at a highest weight vector, from an expansion in PBW monomials. -/
theorem rootEntry_eq_mapAlgHom_cartanPart (hΛ : Λ.IsHighest top l) (h : IsStandardData D d w)
    {c : PBWIndex w → PowerSeries k} (hc : IsAdicNull (X : PowerSeries k) c)
    {x : RootPower D.a d 1}
    (hx : HasAdicSum (X : PowerSeries k)
      (fun J ↦ c J • rootLeg D.a d 0 (pbwMonomial D d w J.1 J.2.1 J.2.2)) x) :
    Λ.toMatrixRep.rootEntry top top x =
      mapAlgHom (MvPolynomial.aeval fun j ↦ (d j : k) * (l j : k)) (cartanPart c) := by
  classical
  have h1 := hasAdicSum_comp_of_injective (hx.map (Λ.toMatrixRep.rootEntry top top))
    (e := fun κ : I → ℕ ↦ ((0, κ, 0) : PBWIndex w)) (fun κ κ' e ↦ congrArg (·.2.1) e)
    fun J hJ ↦ by
      rw [map_smul, MatrixRep.rootEntry_rootLeg, hΛ.entry_pbwMonomial h J, if_neg, map_zero,
        smul_zero]
      exact fun e ↦ hJ ⟨J.2.1, Prod.ext e.1.symm (Prod.ext rfl e.2.symm)⟩
  refine HasAdicSum.unique (fun z hz ↦ series_eq_zero z fun N ↦ ?_) ?_
    (hasAdicSum_mapAlgHom_cartanPart hc _)
  · simpa using hz N
  · refine (iff_of_eq (congrArg (fun f ↦ HasAdicSum (X : PowerSeries k) f _)
      (funext fun κ ↦ ?_))).1 h1
    rw [Function.comp_apply, map_smul, MatrixRep.rootEntry_rootLeg,
      hΛ.entry_pbwMonomial h (0, κ, 0), if_pos ⟨rfl, rfl⟩, HAdic.squareParameter_C, smul_eq_mul,
      mul_comm]

/-- The diagonal entry at a highest weight vector, from rescaled monomials. -/
theorem rootEntry_eq_cartanEval_cartanPart (hΛ : Λ.IsHighest top l) (h : IsStandardData D d w)
    {c : (Fin 1 → PBWIndex w) → PowerSeries k} (hc : IsAdicNull (X : PowerSeries k) c)
    {x : RootPower D.a d 1}
    (hx : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) x) :
    Λ.toMatrixRep.rootEntry top top x =
      cartanEval (fun j ↦ (d j : k) * (l j : k)) (cartanPart fun J ↦ c fun _ ↦ J) := by
  classical
  let e : PBWIndex w ≃ (Fin 1 → PBWIndex w) := (Equiv.funUnique (Fin 1) (PBWIndex w)).symm
  have hc' : IsAdicNull (X : PowerSeries k) fun J : PBWIndex w ↦ c fun _ ↦ J := fun N ↦
    ((hc N).preimage (f := fun J _ ↦ J) fun J _ J' _ hJ ↦ congrFun hJ 0)
  have hnull : IsAdicNull (X : PowerSeries k) fun J : PBWIndex w ↦
      (X : PowerSeries k) ^ J.degree * c fun _ ↦ J := fun N ↦ by
    refine (hc' N).subset fun J hJ ↦ ?_
    rintro ⟨y, hy⟩
    refine hJ ⟨(X : PowerSeries k) ^ J.degree * y, ?_⟩
    simp only [smul_eq_mul] at hy ⊢
    rw [hy, mul_left_comm]
  have hcoeff : cartanEval (fun j ↦ (d j : k) * (l j : k)) (cartanPart fun J ↦ c fun _ ↦ J) =
      mapAlgHom (MvPolynomial.aeval fun j ↦ (d j : k) * (l j : k))
        (cartanPart fun J : PBWIndex w ↦ (X : PowerSeries k) ^ J.degree * c fun _ ↦ J) := by
    refine HasAdicSum.unique (fun z hz ↦ series_eq_zero z fun N ↦ by simpa using hz N)
      (hasAdicSum_cartanEval_cartanPart hc' _) ?_
    refine (iff_of_eq (congrArg (fun f ↦ HasAdicSum (X : PowerSeries k) f _) (funext fun κ ↦ ?_))).1
      (hasAdicSum_mapAlgHom_cartanPart hnull _)
    simp [PBWIndex.degree, mul_assoc]
  rw [hcoeff]
  refine rootEntry_eq_mapAlgHom_cartanPart hΛ h hnull ?_
  refine (iff_of_eq (congrArg (fun f ↦ HasAdicSum (X : PowerSeries k) f x) (funext fun J ↦ ?_))).1
      (hx.comp_equiv e)
  have he : e J = fun _ ↦ J := funext fun i ↦ by simp [e]
  rw [Function.comp_apply, he]
  simp [coreTensorBasis, List.ofFn_succ, smul_smul, mul_comm]

/-- A central element acts on a highest weight module by its diagonal entry at the highest weight
vector. -/
theorem rootHom_eq_scalarSeries (hΛ : Λ.IsHighest top l) {x : RootPower D.a d 1}
    (hx : ∀ y, Commute x y) :
    Λ.toMatrixRep.rootHom x = scalarSeries (Λ.toMatrixRep.rootEntry top top x) := by
  have hgen : ∀ u, Commute (Λ.toMatrixRep.rootHom x)
      (HAdic.squareParameter (k := k) (Λ.toMatrixRep.toHom u)) := fun u ↦ by
    rw [← MatrixRep.rootHom_rootLeg]
    exact (hx _).map _
  refine hΛ.eq_scalarSeries (fun a ↦ ?_) fun i ↦ ?_
  · rcases eq_or_ne a top with rfl | ha
    · rw [if_pos rfl]; rfl
    · rw [if_neg ha]
      refine hΛ.entry_eq_zero_of_commute (fun j ↦ ?_) ha
      simpa [LatticeRep.toHom_H, HAdic.squareParameter_C] using hgen (H D.a d j)
  · simpa [F, HAdic.extend_apply_C] using hgen (F D.a d i)

/-- A central element of the core subalgebra acts on a highest weight module of weight `l` by the
value of its Cartan part at `l`. -/
theorem rootHom_eq_scalarSeries_cartanEval (hΛ : Λ.IsHighest top l) (h : IsStandardData D d w)
    {c : (Fin 1 → PBWIndex w) → PowerSeries k} (hc : IsAdicNull (X : PowerSeries k) c)
    {x : RootPower D.a d 1}
    (hx : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) x)
    (hcen : ∀ y, Commute x y) :
    Λ.toMatrixRep.rootHom x =
      scalarSeries (cartanEval (fun j ↦ (d j : k) * (l j : k))
          (cartanPart fun J ↦ c fun _ ↦ J)) := by
  rw [rootHom_eq_scalarSeries hΛ hcen, rootEntry_eq_cartanEval_cartanPart hΛ h hc hx]

end Canon.FormalQuantumGroup

end
