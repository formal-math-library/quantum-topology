/-
The genus of a trisection diagram bounds its numbers of one-handles.
-/
import Canon.Lemmas.HandleCalculus.OneHandlebody.Homotopy
import Canon.Lemmas.Manifold3.HeegaardRank

/-!
# The genus of a trisection diagram bounds its numbers of one-handles

The boundary of each piece of a trisected manifold is a Heegaard splitting of genus `g` whose
fundamental group maps onto a free group of rank `k c`, so `k c ≤ g`.

## Main results

* `HandleCalculus.k_le_genus`
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Forgetting the last coordinate of the boundary of the model has a section. -/
theorem exists_forget_section (k : ℕ) :
    ∃ (r : C(frontier (Trisection.model k), Manifold3.smoothHandlebody k))
      (s : C(Manifold3.smoothHandlebody k, frontier (Trisection.model k))),
      r.comp s = ContinuousMap.id _ := by
  have hsub := (Model.isClosed_model k).frontier_subset
  let lift : Manifold3.smoothHandlebody k → EuclideanSpace ℝ (Fin 4) := fun p =>
    !₂[p.1 0, p.1 1, p.1 2, Real.sqrt (-(Model.height k !₂[p.1 0, p.1 1, p.1 2, 0]))]
  have hmem : ∀ p, lift p ∈ frontier (Trisection.model k) := fun p => by
    rw [Model.frontier_model]
    show Model.height k _ = 0
    have h : Model.height k !₂[p.1 0, p.1 1, p.1 2, 0] ≤ 0 :=
      Model.mem_model_iff.1 (OneHandlebody.slice k p).2
    simp only [lift]
    unfold Model.height at h ⊢
    simp only [Matrix.cons_val] at h ⊢
    rw [Real.sq_sqrt (by linarith)]
    ring
  refine ⟨(OneHandlebody.forget k).comp
    ⟨fun q => ⟨q, hsub q.2⟩, continuous_subtype_val.subtype_mk _⟩,
    ⟨fun p => ⟨lift p, hmem p⟩,
      Continuous.subtype_mk (by have := Model.continuous_height k; fun_prop) _⟩, ?_⟩
  ext p i
  fin_cases i <;> simp [OneHandlebody.forget, lift]

/-- **The number of one-handles is at most the genus.** -/
theorem k_le_genus (T : Trisection.Diagram) (c : Fin 3) : T.k c ≤ T.genus := by
  classical
  obtain ⟨j, H₁, H₂, -, -, hd⟩ := T.isTrisectionDiagram c
  obtain ⟨r, s, hrs⟩ := exists_forget_section (T.k c)
  have hne : Nonempty (Manifold3.smoothHandlebody (T.k c)) :=
    (Manifold3.isPathConnected_smoothHandlebody (T.k c)).nonempty.to_subtype
  obtain ⟨p₀⟩ := hne
  have hp : r (s p₀) = p₀ := congrArg (fun f => f p₀) hrs
  obtain ⟨gen, hgen⟩ := hd.isHeegaardSplitting.exists_closure_range_eq_top (s p₀)
  obtain ⟨ψ⟩ := OneHandlebody.nonempty_mulEquiv_freeGroup (T.k c) (OneHandlebody.slice _ p₀)
  let η := OneHandlebody.homotopyEquiv (T.k c)
  have hsurj : Function.Surjective (FundamentalGroup.mapOfEq r hp) := fun γ => by
    refine ⟨FundamentalGroup.map s p₀ γ, ?_⟩
    induction γ using Quotient.inductionOn with
    | h γ =>
      rw [FundamentalGroup.mapOfEq_apply]
      show ((Path.Homotopic.Quotient.mk γ).map s |>.map r).cast _ _ = Path.Homotopic.Quotient.mk γ
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast _ hp.symm hp.symm]
      refine congrArg _ ?_
      apply Path.ext
      funext t
      exact congrArg (fun f => f (γ t)) hrs
  let φ : FundamentalGroup (Manifold3.smoothHandlebody (T.k c)) p₀ ≃* FreeGroup (Fin (T.k c)) :=
    ((FundamentalGroup.mulEquivOfHomotopyEquiv η.symm p₀).trans ψ)
  let π := φ.toMonoidHom.comp (FundamentalGroup.mapOfEq r hp)
  have hπ : Function.Surjective π := φ.surjective.comp hsurj
  have htop : Subgroup.closure (range fun i => π (gen i)) = ⊤ := by
    rw [← Subgroup.map_top_of_surjective π hπ, ← hgen, MonoidHom.map_closure, ← range_comp]
    rfl
  let G := Multiplicative (ZMod 2)
  have hinj : Function.Injective
      (fun (u : Fin (T.k c) → G) (i : Fin T.genus) => FreeGroup.lift u (π (gen i))) :=
    fun u v huv => FreeGroup.lift.injective (MonoidHom.eq_of_eqOn_dense htop
      (forall_mem_range.2 (congrFun huv)))
  have h2 := Fintype.card_le_of_injective _ hinj
  simp [G] at h2
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 h2

end HandleCalculus

end
