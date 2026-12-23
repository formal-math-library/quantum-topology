import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleCount
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceTensor
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateSum
import Canon.Other.Proofs.Lemmas.Skein.StatedIsotopy.Separated
import Canon.Other.Proofs.Skein.QuantumTrace.StatedTrace

/-!
# The trace of a stack of arcs in a triangle

In an ideal triangle the trace of vertical arcs between different sides, one above the other, is
a multiple of the monomial of the sums of the signs on the sides, and a unit multiple when all
signs are positive.

## Main results

* `Canon.IdealTriangulation.exists_value_eq_zpow_smul_monomial`: the value of such a stack.
* `Canon.IdealTriangulation.exists_value_eq_smul_monomial`: its shape, a unit for positive signs.
-/

noncomputable section

open scoped Manifold

open scoped Matrix

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

variable {P : MarkedSurface} {R : Type*} [CommRing R]

/-- An algebra map with the values of a triangle sends vertical arcs between different sides of
an ideal triangle, passing one below the next, to a power of the parameter times the product of
the corner values of their signs, zero for `(-, +)` and one otherwise, times the monomial of the
sums of their signs. Of the arc `i` the end `(i, b i)` is on the side after that of the other. -/
theorem exists_value_eq_zpow_smul_monomial (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    (ω : Rˣ) (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (α : StatedTangle P.punctured) (hloop : α.numLoops = 0)
    (hinj : ∀ i, Set.InjOn (fun t => (α.arc i t).proj.1) (Set.Icc 0 1))
    (hvert : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (α.arc i t).vector = (0, c))
    (onEdge : α.End → Fin T.numEdges) (hedge : ∀ p, T.EndOnEdge α.toTangle p (onEdge p))
    (b : Fin α.numArcs → Bool)
    (hcorner : ∀ i, ∃ f n, T.side f (n + 1) = onEdge (i, b i) ∧ T.side f n = onEdge (i, !b i))
    (r : Fin α.numArcs → ℤ) (hr : Function.Injective r)
    (hsep : ∀ i j, r i < r j → α.IsBelow i j) :
    ∃ z : ℤ, unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)) =
        (((ω ^ z : Rˣ) : R) *
          ∏ i, if α.state (i, b i) = -1 ∧ α.state (i, !b i) = 1 then 0 else 1) •
          monomial ω T.gluing.skewAdjacency (signSum onEdge α.state) := by
  classical
  have hiso : ∀ {a b : StatedTangle P.punctured}, a.IsIsotopic b →
      StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ a =
        StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ b := fun h => by
    simp only [StatedSkeinAlgebra.mk, freeClass, TangleClass.mk]
    exact congrArg (fun c => Ideal.Quotient.mk _ (MonoidAlgebra.single c 1)) (Quotient.sound h)
  obtain ⟨hF, hside⟩ := hP.numFaces_eq_one_and_side_injective T
  obtain ⟨k, hn⟩ : ∃ k, α.numArcs = k := ⟨_, rfl⟩
  induction k generalizing α with
  | zero =>
    have : IsEmpty (Fin α.numArcs) := ⟨fun i => (Fin.cast hn i).elim0⟩
    have he : α.IsIsotopic (StatedTangle.empty P.punctured) := .rel _ _
      ⟨finCongr hn, fun _ => false, ⟨finCongr hloop, fun _ => false,
        fun i => (Fin.cast hloop i).elim0, fun i => (Fin.cast hn i).elim0,
        fun i => (Fin.cast hloop i).elim0, fun i => (Fin.cast hn i).elim0,
        fun _ => by
          convert α.isTangleBand using 1 <;> funext i <;>
            first | exact (Fin.cast hloop i).elim0 | exact (Fin.cast hn i).elim0,
        fun i => (Fin.cast hloop i).elim0, fun i => (Fin.cast hn i).elim0,
        fun i => (Fin.cast hloop i).elim0, fun i => (Fin.cast hn i).elim0⟩,
        fun i => (Fin.cast hn i).elim0⟩
    have h1 : StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹
        (StatedTangle.empty P.punctured) = (1 : StatedSkeinAlgebra _ ω⁻¹) := rfl
    have h0 : signSum onEdge α.state = 0 := by
      funext e
      simp [signSum]
    refine ⟨0, ?_⟩
    rw [hiso he, h1, map_one, h0, monomial_zero, unop_one, Fintype.prod_empty, zpow_zero,
      Units.val_one, one_mul, one_smul]
  | succ k ih =>
    have : Nonempty (Fin α.numArcs) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max r
    let f : Fin 1 → Fin α.numArcs := fun _ => i₀
    let φ : Fin k → Fin α.numArcs := fun j => Fin.cast hn.symm (Fin.succAbove (Fin.cast hn i₀) j)
    have hf : Function.Injective f := fun a b _ => Subsingleton.elim a b
    have hφ : Function.Injective φ :=
      (Fin.cast_injective _).comp Fin.succAbove_right_injective
    have hne : ∀ j, φ j ≠ i₀ := fun j h =>
      Fin.succAbove_ne (Fin.cast hn i₀) j (Fin.ext (congrArg Fin.val h :))
    have hbij : Function.Bijective (Fin.append f φ) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [hn, add_comm]⟩
      exact Fin.append_injective_iff.2 ⟨hf, hφ, fun a b h => hne b h.symm⟩
    have hlt : ∀ i j, α.IsBelow (φ j) (f i) := fun i j =>
      hsep _ _ (lt_of_le_of_ne (hi₀ _) fun e => hne j (hr e))
    have hstack := α.isIsotopic_stack_part hloop hf hφ hbij hlt
    obtain ⟨z, hz⟩ := ih (α.part φ hφ) rfl (fun i => hinj _) (fun i => hvert _)
      (fun p => onEdge (φ p.1, p.2)) (fun p => hedge _) (b ∘ φ) (fun i => hcorner _)
      (r ∘ φ) (hr.comp hφ) (fun i j h => hsep _ _ h) rfl
    have harc : (α.part f hf).IsVerticalArc :=
      ⟨rfl, rfl, fun i => ⟨hinj _, hvert _⟩⟩
    -- the value of the top arc
    have hd : unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ (α.part f hf))) =
        (if α.state (i₀, b i₀) = -1 ∧ α.state (i₀, !b i₀) = 1 then (0 : R) else 1) •
          monomial ω T.gluing.skewAdjacency
            (Pi.single (onEdge (i₀, false)) (α.state (i₀, false) : ℤ) +
              Pi.single (onEdge (i₀, true)) (α.state (i₀, true) : ℤ)) := by
      obtain ⟨t, n, hn₁, hn₂⟩ := hcorner i₀
      refine (hg (α.part f hf) (0, b i₀) (0, !b i₀) harc (by simp) t n ?_ ?_).trans ?_
      · exact (show T.gluing.side _ (n + 1) = onEdge (i₀, b i₀) from hn₁) ▸ hedge (i₀, b i₀)
      · exact (show T.gluing.side _ n = onEdge (i₀, !b i₀) from hn₂) ▸ hedge (i₀, !b i₀)
      · rw [show T.gluing.side t (n + 1) = onEdge (i₀, b i₀) from hn₁,
          show T.gluing.side t n = onEdge (i₀, !b i₀) from hn₂]
        cases b i₀ <;> simp only [Bool.not_false, Bool.not_true, add_comm, f] <;> split_ifs <;>
          simp [*]
    have hsum : signSum onEdge α.state =
        (Pi.single (onEdge (i₀, false)) (α.state (i₀, false) : ℤ) +
          Pi.single (onEdge (i₀, true)) (α.state (i₀, true) : ℤ)) +
        signSum (fun p : Fin k × Bool => onEdge (φ p.1, p.2))
          (fun p => α.state (φ p.1, p.2)) := by
      funext e
      simp only [signSum, Finset.sum_filter, Pi.add_apply, Fintype.sum_prod_type,
        Fintype.sum_bool]
      rw [← (Equiv.ofBijective _ hbij).sum_comp, Fin.sum_univ_add]
      simp [f, Pi.single_apply, add_comm, eq_comm]
    rw [← hiso hstack, ← StatedSkeinAlgebra.mk_mul_mk, map_mul, unop_mul, hd, hz,
      smul_mul_smul_comm, monomial_mul_monomial, smul_smul, hsum,
      add_comm (signSum _ _)]
    refine ⟨z + (signSum (fun p : Fin k × Bool => onEdge (φ p.1, p.2))
      fun p => α.state (φ p.1, p.2)) ⬝ᵥ T.gluing.skewAdjacency.mulVec
        (Pi.single (onEdge (i₀, false)) (α.state (i₀, false) : ℤ) +
          Pi.single (onEdge (i₀, true)) (α.state (i₀, true) : ℤ)), congrArg (· • _) ?_⟩
    rw [← (Equiv.ofBijective _ hbij).prod_comp, Fin.prod_univ_add, zpow_add]
    simp only [Equiv.ofBijective_apply, Fin.append_left, Fin.append_right, Fintype.prod_unique,
      Function.comp_apply, Units.val_mul, f]
    ring

/-- Of two different edges of an ideal triangle one is the side after that of the other. -/
theorem exists_side_succ_of_ne (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    {ι : Type*} (e : ι × Bool → Fin T.numEdges) {i : ι} (h : e (i, false) ≠ e (i, true)) :
    ∃ b f n, T.side f (n + 1) = e (i, b) ∧ T.side f n = e (i, !b) := by
  obtain ⟨hF, -⟩ := hP.numFaces_eq_one_and_side_injective T
  -- every edge is a side of the only face
  have hsurj : ∀ j, ∃ n, T.side ⟨0, by omega⟩ n = j := fun j => by
    obtain ⟨⟨f, n⟩, hn⟩ := T.gluing.exists_side_eq j
    exact ⟨n, by rw [show (⟨0, by omega⟩ : Fin T.numFaces) = f from Fin.ext (by omega)]; exact hn⟩
  obtain ⟨m, hm⟩ := hsurj (e (i, false))
  obtain ⟨n, hn⟩ := hsurj (e (i, true))
  have hmn : m ≠ n := fun h' => h (by rw [← hm, ← hn, h'])
  rcases (show n + 1 = m ∨ m + 1 = n by omega) with h' | h'
  · exact ⟨false, _, n, h' ▸ hm, hn⟩
  · exact ⟨true, _, m, h' ▸ hn, hm⟩

/-- An algebra map with the values of a triangle sends vertical arcs between different sides
of an ideal triangle, passing one below the next, to a multiple of the monomial of the sums of their
signs. -/
theorem exists_value_eq_smul_monomial (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    (ω : Rˣ) (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (α : StatedTangle P.punctured) (hloop : α.numLoops = 0)
    (hinj : ∀ i, Set.InjOn (fun t => (α.arc i t).proj.1) (Set.Icc 0 1))
    (hvert : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (α.arc i t).vector = (0, c))
    (onEdge : α.End → Fin T.numEdges) (hedge : ∀ p, T.EndOnEdge α.toTangle p (onEdge p))
    (hdiff : ∀ i, onEdge (i, false) ≠ onEdge (i, true)) (r : Fin α.numArcs → ℤ)
    (hr : Function.Injective r)
    (hsep : ∀ i j, r i < r j → α.IsBelow i j) :
    ∃ c : R, unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)) =
        c • monomial ω T.gluing.skewAdjacency (signSum onEdge α.state) ∧
      (α.IsPlus → IsUnit c) := by
  have hb := fun i => exists_side_succ_of_ne hP T onEdge (hdiff i)
  choose b hb using hb
  obtain ⟨z, hz⟩ := exists_value_eq_zpow_smul_monomial hP T ω g hg α hloop hinj hvert onEdge hedge
    b hb r hr hsep
  refine ⟨_, hz, fun h => ?_⟩
  simp [h _]

end Canon.IdealTriangulation
