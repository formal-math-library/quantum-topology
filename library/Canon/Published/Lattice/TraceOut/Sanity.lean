/-
Tests for the conditional expectation that traces out finitely many sites.
-/
import Canon.Lemmas.Links.Lattice.TraceOut
import Canon.Published.Lattice.TraceOut
import Canon.Quantum.Lattice.PlanarPath

/-!
# Tests for tracing out finitely many sites

* The map is the identity away from `X` tensored with the normalised trace of `X`, idempotent,
  linear over the operators away from `X`, and onto the algebra of the sites outside `X`.
* The sites of `X` may be traced out one after the other.
* On a finite volume it is the normalised partial trace, and it agrees there with the conditional
  expectation onto a finite volume given by the tracial state.
* A matrix unit of one site and the exchange of two sites have the expected images.
-/

namespace Published.Lattice.TraceOutSanity

open Quantum Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) {X Y Λ : Finset V}

/-- Property. The map is the identity tensored with the normalised trace of `X`: a product `b c` of
an operator `b` of `X` and an operator `c` of sites outside `X` goes to the trace of `b` times
`c`. -/
theorem traceOut_mul_apply (h : Disjoint Y X) (b : VolumeOp d X) (c : VolumeOp d Y) :
    traceOut hι X (ι X b * ι Y c) =
      ((∏ x ∈ X, (d x : ℂ))⁻¹ * ∑ u, opMatrix b u u) • ι Y c :=
  traceOut_mul hι b fun e => hι.commute_apply h c e

/-- Property. Operators of sites outside `X` are fixed. -/
theorem traceOut_apply_of_disjoint (h : Disjoint Y X) (b : VolumeOp d Y) :
    traceOut hι X (ι Y b) = ι Y b :=
  traceOut_of_disjoint hι h b

/-- Property. Applying the map twice is applying it once. -/
theorem traceOut_idempotent (a : A) : traceOut hι X (traceOut hι X a) = traceOut hι X a :=
  traceOut_traceOut hι a

/-- Property. The map is linear over the operators of sites outside `X`. -/
theorem traceOut_mul_mul_apply (h : Disjoint Y X) (b c : VolumeOp d Y) (a : A) :
    traceOut hι X (ι Y b * a * ι Y c) = ι Y b * traceOut hι X a * ι Y c :=
  traceOut_mul_mul hι (fun e => hι.commute_apply h b e) (fun e => hι.commute_apply h c e) a

/-- Property. Tracing out the union of two disjoint sets is tracing out one after the other, so the
map is the product of those of the single sites. -/
theorem traceOut_union_apply (h : Disjoint X Y) (a : A) :
    traceOut hι (X ∪ Y) a = traceOut hι X (traceOut hι Y a) :=
  traceOut_union hι h a

/-- Property. On the operators of a finite volume the map is the normalised partial trace over the
sites of `X`, tensored with the identity of these sites. -/
theorem traceOut_eq_partialTraceOut (h : X ⊆ Λ) (a : VolumeOp d Λ) :
    traceOut hι X (ι Λ a) = ι Λ ((∏ x ∈ X, (d x : ℂ))⁻¹ • localOpOn ({x | (x : V) ∉ X} : Finset Λ)
      (partialTraceOut ({x | (x : V) ∉ X} : Finset Λ) a)) :=
  traceOut_volume hι h a

/-- Property. The image of an operator of a finite volume `Λ` is its conditional expectation, for
the trace, onto the sites of `Λ` outside `X`. -/
theorem isTraceExpectation_traceOut (h : X ⊆ Λ) (a : VolumeOp d Λ) :
    hι.IsTraceExpectation (Λ \ X) (ι Λ a) (traceOut hι X (ι Λ a)) := by
  refine ⟨?_, fun τ _ hτ c => ?_⟩
  · obtain ⟨b, hb⟩ := exists_traceOut_eq hι h a
    exact ⟨b, hb.symm⟩
  · have hc : ∀ e, Commute (ι (Λ \ X) c) (ι X e) := fun e =>
      hι.commute_apply Finset.sdiff_disjoint c e
    have h1 := traceOut_mul_mul hι (fun e => Commute.one_left (ι X e)) hc (ι Λ a)
    rw [one_mul, one_mul] at h1
    rw [← h1, tracial_traceOut hι hτ]

/-- Property. The map is continuous. -/
theorem continuous_traceOut : Continuous (traceOut hι X) := by
  simp only [funext (traceOut_apply hι (X := X))]
  fun_prop

/-- Property. The map is onto the algebra of the sites outside `X`. -/
theorem range_traceOut : Set.range (traceOut hι X) = hι.regionAlgebra (X : Set V)ᶜ := by
  refine Set.Subset.antisymm ?_ fun a ha => ⟨a, traceOut_eq_self hι fun e =>
    hι.commute_of_mem_regionAlgebra disjoint_compl_left ha
      (hι.apply_mem_regionAlgebra subset_rfl e)⟩
  rintro _ ⟨a, rfl⟩
  rw [← (hι.isClosed_regionAlgebra _).closure_eq]
  refine map_mem_closure (continuous_traceOut hι) (hι.dense a) fun x hx => ?_
  obtain ⟨Λ, b, rfl⟩ := Set.mem_iUnion.1 hx
  obtain ⟨⟨c, hc⟩, -⟩ := isTraceExpectation_traceOut hι Finset.subset_union_right
    (includeOp (Finset.subset_union_left (s₂ := X)) b)
  rw [hι.apply_includeOp] at hc
  rw [← hc]
  exact hι.apply_mem_regionAlgebra (fun x hx => (Finset.mem_sdiff.1 hx).2) c

/-- The normalised trace of a matrix unit of one site. -/
theorem normTrace_matrixUnit (x : V) (u v : ∀ y : ({x} : Finset V), Fin (d y)) :
    (∏ x ∈ {x}, (d x : ℂ))⁻¹ * ∑ w, opMatrix (matrixUnit {x} u v) w w =
      if u = v then (d x : ℂ)⁻¹ else 0 := by
  rw [opMatrix_matrixUnit]
  simp only [Finset.prod_singleton, Matrix.single_apply]
  split_ifs with h
  · subst h
    simp
  · rw [Finset.sum_eq_zero fun w _ => if_neg fun hw => h (hw.1.trans hw.2.symm), mul_zero]

/-- Value. On a site with `d x` levels a matrix unit goes to `1 / d x` on the diagonal and to `0`
elsewhere. -/
theorem traceOut_matrixUnit (x : V) (u v : ∀ y : ({x} : Finset V), Fin (d y)) :
    traceOut hι {x} (ι {x} (matrixUnit {x} u v)) = if u = v then (d x : ℂ)⁻¹ • 1 else 0 := by
  rw [traceOut_self, normTrace_matrixUnit, ite_smul, zero_smul]

/-- Example. In the algebra of the chain of qubits on `ℤ`, tracing out the site `0` sends the
projection onto the state `0` of this site to `1 / 2`. -/
theorem exists_qubit_chain : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι),
    Nontrivial A ∧ traceOut hι {0} (ι {0} (matrixUnit {0} (fun _ => 0) fun _ => 0)) =
      (2 : ℂ)⁻¹ • 1 := by
  obtain ⟨A, _, ι, hι⟩ := exists_isQuasiLocalAlgebra (fun _ : ℤ => 2) fun _ => one_le_two
  exact ⟨A, _, ι, hι, (hι.injective ∅).nontrivial, by rw [traceOut_matrixUnit, if_pos rfl]; rfl⟩

/-- Example. On two sites with `n` levels, the operator exchanging them goes to `1 / n`. -/
theorem traceOut_exchange {n : ℕ} {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {x y : V} (hxy : x ≠ y) :
    traceOut hι {x} (∑ i : Fin n, ∑ j : Fin n,
      ι {x} (matrixUnit {x} (fun _ => i) fun _ => j) *
        ι {y} (matrixUnit {y} (fun _ => j) fun _ => i)) = (n : ℂ)⁻¹ • 1 := by
  have h : ∀ i j : Fin n, traceOut hι {x} (ι {x} (matrixUnit {x} (fun _ => i) fun _ => j) *
      ι {y} (matrixUnit {y} (fun _ => j) fun _ => i)) =
        if i = j then (n : ℂ)⁻¹ • ι {y} (matrixUnit {y} (fun _ => i) fun _ => i) else 0 := by
    intro i j
    rw [traceOut_mul hι _ fun e => hι.commute_apply (by simpa using hxy.symm) _ e,
      normTrace_matrixUnit]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, if_neg fun h => hij (congrFun h ⟨x, Finset.mem_singleton_self x⟩), zero_smul]
  simp only [map_sum, h, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.smul_sum, ← map_one (ι {y}), ← sum_matrixUnit_self, map_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique ({y} : Finset V) (Fin n)).symm _ _ fun i => rfl

end Published.Lattice.TraceOutSanity
