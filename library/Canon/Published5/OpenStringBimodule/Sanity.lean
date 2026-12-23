import Canon.Lemmas.Links5.Connection.Compactness
import Canon.Lemmas.Links5.Connection.Fusion
import Canon.Lemmas.FurtherNotions.VonNeumann.BimoduleMaps
import Canon.Lemmas.Published5.ConnectionSum
import Canon.Published5.ConnectionProduct
import Canon.Published5.FlatField.Basic.Sanity
import Canon.Published5.OpenStringBimodule
import Canon.Published5.StringAlgebra.Sanity
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Tests for the bimodule of open strings

* The actions of strings on open strings, and that they determine the actions of the string
  algebras.
* Example: the trivial connection gives the standard bimodule.
* The bimodule is not zero if and only if there is a vertical edge.
* The sum of two connections gives the direct sum of the bimodules.
* The bimodules of two connections are isomorphic if and only if there is a unitary flat field.
-/

namespace Published5.OpenStringBimoduleSanity

open CategoryTheory OpenStringsSanity PathSystem StringAlgebraSanity VonNeumannAlgebra
open scoped Matrix

variable {K L : PointedGraph} {α β : Connection K L} {n : ℕ}

theorem amplify_of_isOpenString {w : L.Vertex} {θ θ' : L.Path n w} {b : L.Strings}
    (hb : IsOpenString (R := L.paths) b θ θ') : ∀ i ≥ n, b.1 (i + 1) = amplify L.Edge (b.1 i) :=
  fun i hi => funext fun v => (hb.2 i hi v).trans (Matrix.one_mul _)

theorem right_string (b : L.Strings) (x : L.paths.intertwiners α.paths) :
    (α.toBimodule.right (string b)).unop (vector x) = vector (comp x b) := by
  refine (Connection.right_vector _ x).trans ?_
  rw [string, PointedGraph.toCLM_vacuum, toCLM_vector]

/-- Value. The string `(σ, σ')` multiplied by the open string `(ξ m, η)` with the vertical edge `m`
is `(σ m, η)` if `σ' = ξ`, and otherwise `0`. -/
theorem left_openString {v : K.Vertex} {w : L.Vertex} {σ σ' ξ : K.Path n v} {m : α.Edge v w}
    {η : L.Path n w} {a : K.Strings} {x y : L.paths.intertwiners α.paths}
    (ha : IsOpenString (R := K.paths) a σ σ') (hx : IsOpenString (R := α.paths) x ⟨v, ξ, m⟩ η)
    (hy : IsOpenString (R := α.paths) y ⟨v, σ, m⟩ η) :
    α.toBimodule.left (string a) (vector x) = if σ' = ξ then vector y else 0 := by
  refine (DFunLike.congr_fun (α.left_toCLM a) _).trans ?_
  rw [hx.vector_eq, hy.vector_eq]
  refine (toCLM_leftMul_openVector (amplify_of_isOpenString ha) ξ m η).trans ?_
  rw [ha.1, Pi.single_eq_same]
  simp only [Matrix.single_apply, ite_and, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rfl

/-- Value. The open string `(ρ, η)` multiplied by the string `(θ, θ')` is `(ρ, θ')` if `η = θ`, and
otherwise `0`. -/
theorem right_openString {w : L.Vertex} {ρ : α.paths.path n w} {η θ θ' : L.Path n w} {b : L.Strings}
    {x y : L.paths.intertwiners α.paths} (hb : IsOpenString (R := L.paths) b θ θ')
    (hx : IsOpenString (R := α.paths) x ρ η) (hy : IsOpenString (R := α.paths) y ρ θ') :
    (α.toBimodule.right (string b)).unop (vector x) = if η = θ then vector y else 0 := by
  rw [hx.vector_eq, hy.vector_eq]
  refine (apply_openVector (amplify_of_isOpenString hb) (right_string b) ρ η).trans ?_
  rw [hb.1, Pi.single_eq_same]
  simp only [Matrix.single_apply, ite_and, ite_smul, one_smul, zero_smul, eq_comm (a := θ),
    ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The bimodule of the source. It has vectors `v ξ m η` for the open strings `(ξ m, η)`. An open
string is the sum of longer ones, with the numbers of the cells as coefficients. Strings of the
upper graph act on the path `ξ`, and strings of the lower graph act on the path `η`. -/
theorem exists_openVectors (α : Connection K L) :
    ∃ v : ∀ {n : ℕ} {x z}, K.Path n x → α.Edge x z → L.Path n z → α.toBimodule.space,
      ∀ {n : ℕ} {x z} (ξ : K.Path n x) (m : α.Edge x z) (η : L.Path n z), v ξ m η ≠ 0 ∧
        v ξ m η = ∑ w, ∑ l : L.Edge z w, ∑ y, ∑ k : K.Edge x y, ∑ m' : α.Edge y w,
          α.val k m m' l • v (n := n + 1) ⟨x, ξ, k⟩ m' ⟨z, η, l⟩ ∧
        (∀ a : K.Strings, (∀ i ≥ n, a.1 (i + 1) = amplify K.Edge (a.1 i)) →
          α.toBimodule.left ⟨toCLM a, PointedGraph.toCLM_mem a⟩ (v ξ m η) = ∑ σ, a.1 n x σ ξ •
          v σ m η) ∧
        ∀ b : L.Strings, (∀ i ≥ n, b.1 (i + 1) = amplify L.Edge (b.1 i)) →
          (α.toBimodule.right ⟨toCLM b, PointedGraph.toCLM_mem b⟩).unop (v ξ m η) =
            ∑ θ, b.1 n z η θ • v ξ m θ := by
  refine ⟨fun {n x z} ξ m η => openVector (R := α.paths) ⟨x, ξ, m⟩ η, fun {n x z} ξ m η =>
    ⟨?_, openVector_connection ξ m η, fun a ha => ?_, fun b hb =>
    apply_openVector hb (right_string b) _ η⟩⟩
  · obtain ⟨s, hs, h⟩ := exists_openString_ne_zero (R := α.paths)
      (⟨x, ξ, m⟩ : Prolong (K.Path n) α.Edge z) η
    rwa [hs.vector_eq] at h
  · exact (DFunLike.congr_fun (α.left_toCLM a) _).trans (toCLM_leftMul_openVector ha ξ m η)

/-- The strings determine the left action of the string algebra. -/
theorem left_unique
    {f : K.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (α.toBimodule.space →L[ℂ] α.toBimodule.space)}
    (hf : IsNormalMap fun k => f k)
    (h : ∀ a : K.Strings, f (string a) = α.toBimodule.left (string a)) :
    f = α.toBimodule.left :=
  DFunLike.ext _ _ fun k => Connection.comp_eq_comp_of_strings (T := .id ℂ _) hf α.left_normal h k

/-- The strings determine the right action of the string algebra. -/
theorem right_unique
    {f : L.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (α.toBimodule.space →L[ℂ] α.toBimodule.space)ᵐᵒᵖ}
    (hf : IsNormalMap fun y => (f y).unop)
    (h : ∀ b : L.Strings, f (string b) = α.toBimodule.right (string b)) : f = α.toBimodule.right :=
  Connection.right_action_ext hf α.right_normal h

/-- Example. The bimodule of the trivial connection is the standard bimodule. -/
theorem nonempty_iso_standardForm (K : PointedGraph) :
    Nonempty (K.standardForm.toBimodule ≅ (Connection.one K).toBimodule) :=
  ⟨Connection.unitIso K⟩

/-- The bimodule is not zero if and only if there is a vertical edge. -/
theorem nontrivial_iff (α : Connection K L) :
    Nontrivial α.toBimodule.space ↔ ∃ x z, Nonempty (α.Edge x z) := by
  refine ⟨fun ⟨u, v, h⟩ => ?_, fun ⟨x, z, ⟨m⟩⟩ => ?_⟩
  · by_contra! h1
    have h2 : (1 : α.paths.Space →L[ℂ] α.paths.Space) = 0 := ext_vector fun y => by
      have h3 : y = (0 : ℂ) • y := Subtype.ext <| funext fun n => funext fun w =>
        Matrix.ext fun ρ _ =>
        (h1 ρ.1 w).elim ρ.2.2
      exact (congrArg vector h3).trans ((vector_smul 0 y).trans (zero_smul ℂ _))
    exact h ((DFunLike.congr_fun h2 u).trans (DFunLike.congr_fun h2 v).symm)
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (K.eventually_nonempty_path.and L.eventually_nonempty_path)
    obtain ⟨n, hn, hx⟩ : ∃ n, N ≤ n ∧ K.odd x = n.bodd := by
      by_cases h : K.odd x = N.bodd
      · exact ⟨N, le_rfl, h⟩
      · exact ⟨N + 1, N.le_succ, by rw [Nat.bodd_succ]; exact Bool.eq_not_of_ne h⟩
    obtain ⟨p⟩ := (hN n hn).1 x hx
    obtain ⟨η⟩ := (hN n hn).2 z ((α.odd_of_edge m).trans hx)
    obtain ⟨y, -, hy⟩ :=
      exists_openString_ne_zero (R := α.paths) (⟨x, p, m⟩ : Prolong (K.Path n) α.Edge z) η
    exact ⟨vector y, 0, hy⟩

theorem toCLM_of_conjTranspose {u : FlatField α β} {v : FlatField β α}
    (hv : ∀ x z, v.val x z = (u.val x z)ᴴ) : v.toHom.toCLM = ContinuousLinearMap.adjoint
    u.toHom.toCLM := by
  refine Eq.trans (congrArg toCLM (Subtype.ext ?_)) (adjoint_toCLM u.toIntertwiner).symm
  exact funext fun n => funext fun w => (congrArg (whisker (K.Path n) · w) (funext fun x =>
    funext (hv x))).trans (whisker_conjTranspose u.val w).symm

theorem fromRows_isometries {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {i : Matrix (A ⊕ B) A ℂ} {j : Matrix (A ⊕ B) B ℂ} (hi : i = .fromRows 1 0)
    (hj : j = .fromRows 0 1) :
    iᴴ * i = 1 ∧ jᴴ * j = 1 ∧ iᴴ * j = 0 ∧ i * iᴴ + j * jᴴ = 1 := by
  subst hi hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  · simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  · simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  · ext (a | a) (b | b) <;> simp [Matrix.one_apply, eq_comm]

/-- The bimodule of the sum of two connections is the direct sum of their bimodules. -/
theorem exists_hom_sum (α β : Connection K L) :
    ∃ (i : α.toBimodule ⟶ (α.sum β).toBimodule) (j : β.toBimodule ⟶ (α.sum β).toBimodule),
      (∀ v w, ‖i.toCLM v + j.toCLM w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2) ∧
        ∀ u, ∃ v w, i.toCLM v + j.toCLM w = u := by
  let i : FlatField α (α.sum β) := ⟨fun x z => .fromRows 1 0, fun k m m' l => by
    rw [Connection.sum_edge_sum]
    rcases m' with m' | m' <;> simp [Connection.sum, Connection.sumVal, Matrix.one_apply]⟩
  let j : FlatField β (α.sum β) := ⟨fun x z => .fromRows 0 1, fun k m m' l => by
    rw [Connection.sum_edge_sum]
    rcases m' with m' | m' <;> simp [Connection.sum, Connection.sumVal, Matrix.one_apply]⟩
  obtain ⟨i', hi⟩ := FlatFieldSanity.exists_val_eq_conjTranspose i
  obtain ⟨j', hj⟩ := FlatFieldSanity.exists_val_eq_conjTranspose j
  have h := fun x z => fromRows_isometries (A := α.Edge x z) (B := β.Edge x z) rfl rfl
  have h1 : ContinuousLinearMap.adjoint i.toHom.toCLM ∘L i.toHom.toCLM = 1 := by
    rw [← toCLM_of_conjTranspose hi]
    refine congrArg Bimodule.Hom.toCLM (FlatField.toHom_comp (u := i) (v := i') fun x z => ?_)
    exact (congrArg (· * _) (hi x z)).trans (h x z).1
  have h2 : ContinuousLinearMap.adjoint j.toHom.toCLM ∘L j.toHom.toCLM = 1 := by
    rw [← toCLM_of_conjTranspose hj]
    refine congrArg Bimodule.Hom.toCLM (FlatField.toHom_comp (u := j) (v := j') fun x z => ?_)
    exact (congrArg (· * _) (hj x z)).trans (h x z).2.1
  have h3 : ContinuousLinearMap.adjoint i.toHom.toCLM ∘L j.toHom.toCLM = 0 := by
    refine (congrArg (· ∘L _) (toCLM_of_conjTranspose hi).symm).trans ((toCLM_comp _ _).symm.trans
      ((toCLM_eq_toCLM (T := 0) (.of_forall fun n => funext fun w => ?_)).trans (map_zero _)))
    refine (whisker_mul i'.val j.val w).symm.trans (Links5.whisker_eq_zero fun v _ => ?_)
    exact (congrArg (· * _) (hi v w)).trans (h v w).2.2.1
  have h4 : i.toHom.toCLM ∘L i'.toHom.toCLM + j.toHom.toCLM ∘L j'.toHom.toCLM = 1 := by
    refine (congrArg₂ (· + ·) (toCLM_comp _ _).symm (toCLM_comp _ _).symm).trans
      ((map_add _ _ _).symm.trans (toCLM_eq_one (.of_forall fun n => funext fun w => ?_)))
    refine (congrArg₂ (· + ·) (whisker_mul i.val i'.val w).symm
      (whisker_mul j.val j'.val w).symm).trans
      ((Links5.whisker_add _ _ w).symm.trans ?_)
    simp only [hi, hj]
    exact (congrArg (whisker _ · w) (funext fun v => funext fun w => (h v w).2.2.2)).trans
      (whisker_one w)
  refine ⟨i.toHom, j.toHom, fun v w => ?_, fun u => ⟨_, _, DFunLike.congr_fun h4 u⟩⟩
  rw [norm_add_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.comp_apply, h3, zero_apply, inner_zero_right, map_zero, mul_zero,
    add_zero, (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 h1,
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 h2]

/-- The bimodules of two connections are isomorphic if and only if a unitary flat field changes the
vertical edges of the first connection into those of the second. -/
theorem nonempty_iso_iff (α β : Connection K L) : Nonempty (α.toBimodule ≅ β.toBimodule) ↔
    ∃ u : FlatField α β, ∀ x z, (u.val x z)ᴴ * u.val x z = 1 ∧ u.val x z * (u.val x z)ᴴ = 1 := by
  constructor
  · intro h
    obtain ⟨U, hl, hr⟩ := FurtherNotions.BimoduleMaps.nonempty_iso_iff.1 h
    obtain ⟨u, hu⟩ := Links5.bijective_toHom.2 (Bimodule.isoOfUnitary U hl hr).hom
    obtain ⟨v, hv⟩ := FlatFieldSanity.exists_val_eq_conjTranspose u
    have h2 : v.toHom = (Bimodule.isoOfUnitary U hl hr).inv := Bimodule.Hom.ext <|
      (toCLM_of_conjTranspose hv).trans <| (congrArg (fun f : α.toBimodule ⟶ β.toBimodule =>
        ContinuousLinearMap.adjoint f.toCLM) hu).trans U.adjoint_eq_symm
    have h3 : Links5.compFlat u v = Links5.idFlat α := Links5.bijective_toHom.1 <| by
      rw [Links5.toHom_compFlat, Links5.toHom_idFlat, hu, h2, Iso.hom_inv_id]
    have h4 : Links5.compFlat v u = Links5.idFlat β := Links5.bijective_toHom.1 <| by
      rw [Links5.toHom_compFlat, Links5.toHom_idFlat, hu, h2, Iso.inv_hom_id]
    refine ⟨u, fun x z => ?_⟩
    rw [← hv]
    exact ⟨congrFun (congrFun (congrArg FlatField.val h3) x) z,
      congrFun (congrFun (congrArg FlatField.val h4) x) z⟩
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := FlatFieldSanity.exists_val_eq_conjTranspose u
    exact ⟨u.toIso v (fun x z => by rw [hv, (hu x z).1]) fun x z => by rw [hv, (hu x z).2]⟩

end Published5.OpenStringBimoduleSanity
