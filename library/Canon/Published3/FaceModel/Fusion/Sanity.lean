import Canon.Lemmas.Links3.FaceModel.Fusion
import Canon.Lemmas.Links3.FaceModel.JonesFusion
import Canon.Published3.FaceModel.Fusion
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests of the fusion of face models

* fusion of one step gives the face model back, up to a gauge transformation;
* the choice of the functions of the edges matters by a gauge transformation only;
* a face model can be fused exactly when its common eigenspaces have dimension at most one;
* the crossing of two cables acts on the walks of two steps of the fused model by the fused weights,
  and these are unitary;
* the path model of Aharonov, Jones and Landau can be fused, and its fused edges are given by the
  fusion rules.
-/

namespace Published3.FaceModel

open Matrix

variable {V : Type*} [DecidableEq V] [Fintype V] {adj : V → V → Prop} [DecidableRel adj]
  {W : V → V → V → V → ℂ} {m : ℕ} {c : ℂ}

/-- Value. Fusion of one step gives the weights back, up to a gauge transformation: when `z a b` is
the value of the function of the edge from `a` to `b`, the weight of a face is multiplied by the
values of its lower edges and by the complex conjugates of the values of its upper edges. -/
theorem fusedWeight_one (h : ∀ x y, IsUnitaryBraided adj W (1 + 1) x y) (E : FusedEdges adj W 1 c)
    (z : V → V → ℂ) (hz : ∀ a b p, E.vec a b p = z a b) {l d r u : V} (hld : adj l d)
    (hdr : adj d r) (hlu : adj l u) (hur : adj u r) :
    fusedWeight h E l d r u = star (z l u * z u r) * (z l d * z d r) * W l d r u := by
  have hσ : Braid.blockCrossing 1 1 = Braid.BraidGroup.σ (n := 1 + 1) 0 := by
    simp [Braid.blockCrossing]
  have hX : (braidRep (h l r) (Braid.blockCrossing 1 1) : Matrix _ _ ℂ) =
      generator adj W (1 + 1) l r 0 := by
    rw [hσ]
    exact congrArg Subtype.val (Braid.BraidGroup.lift_σ _ _ _ _)
  let w (x : V) (h1 : adj l x) (h2 : adj x r) : Walk adj (1 + 1) l r :=
    ⟨![l, x, r], rfl, rfl, fun j => by fin_cases j <;> assumption⟩
  have hw : ∀ (x : V) (h1 : adj l x) (h2 : adj x r) (p : Walk adj (1 + 1) l r), p.1 1 = x →
      p = w x h1 h2 := fun x h1 h2 p hp => Subtype.ext (funext fun j => by
    fin_cases j
    · exact p.2.1
    · exact hp
    · exact p.2.2.1)
  have hj : ∀ (x : V) (h1 : adj l x) (h2 : adj x r), E.join l x r =
      Pi.single (w x h1 h2) (z l x * z x r) := fun x h1 h2 => funext fun p => by
    by_cases hp : p.1 1 = x
    · rw [← hw x h1 h2 p hp, Pi.single_eq_same]
      exact (dif_pos hp).trans (congrArg₂ _ (hz _ _ _) (hz _ _ _))
    · rw [Pi.single_eq_of_ne fun h' => hp (by rw [h']; rfl)]
      exact dif_neg hp
  rw [fusedWeight, hX, hj u hlu hur, hj d hld hdr, Matrix.mulVec_single, ← Pi.single_star,
    single_dotProduct]
  have hg : generator adj W (1 + 1) l r 0 (w u hlu hur) (w d hld hdr) = W l d r u :=
    if_pos fun j hj => by
      fin_cases j
      · rfl
      · exact absurd rfl hj
      · rfl
  simp only [Pi.smul_apply, Matrix.col_apply, hg, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

/-- Property. The functions of the edges are unique up to phases, and other phases change the
weights by a gauge transformation. -/
theorem exists_fusedWeight_eq (h : ∀ x y, IsUnitaryBraided adj W (m + m) x y)
    (E E' : FusedEdges adj W m c) :
    ∃ z : V → V → ℂ, (∀ a b, ‖z a b‖ = 1) ∧ (∀ a b, E'.vec a b = z a b • E.vec a b) ∧
      ∀ l d r u, fusedWeight h E' l d r u =
        star (z l u * z u r) * (z l d * z d r) * fusedWeight h E l d r u := by
  have key : ∀ a b, ∃ z : ℂ, ‖z‖ = 1 ∧ E'.vec a b = z • E.vec a b := fun a b => by
    obtain ⟨t, ht⟩ := E.exists_eq_smul a b _ (E'.generator_mulVec a b)
    obtain ⟨s, hs⟩ := E'.exists_eq_smul a b _ (E.generator_mulVec a b)
    rcases E.norm a b with h0 | h1
    · exact ⟨1, norm_one, by rw [ht, h0, smul_zero, smul_zero]⟩
    · rcases E'.norm a b with h0' | h1'
      · rw [hs, h0', smul_zero, dotProduct_zero] at h1
        exact absurd h1 zero_ne_one
      · refine ⟨t, ?_, ht⟩
        rw [ht, star_smul, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul,
          mul_one] at h1'
        have h2 := congrArg norm h1'
        rw [norm_mul, norm_star, norm_one] at h2
        exact (mul_self_eq_one_iff.1 h2).resolve_right (by linarith [norm_nonneg t])
  choose z hz hE using key
  refine ⟨z, hz, hE, fun l d r u => ?_⟩
  have hj : ∀ x i y, E'.join x i y = (z x i * z i y) • E.join x i y := fun x i y => by
    ext1 p
    rw [Pi.smul_apply, smul_eq_mul]
    unfold FusedEdges.join
    split_ifs
    · rw [hE, hE, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    · rw [mul_zero]
  rw [fusedWeight, fusedWeight, hj, hj, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc]

/-- Property. A face model can be fused exactly when, for all vertices `a` and `b`, the functions on
the walks of `m` steps from `a` to `b` that all generators multiply by `c` are multiples of one
function. -/
theorem nonempty_fusedEdges_iff : Nonempty (FusedEdges adj W m c) ↔ ∀ a b, ∃ v : Walk adj m a b → ℂ,
    ∀ f : Walk adj m a b → ℂ, (∀ i, generator adj W m a b i *ᵥ f = c • f) → ∃ t : ℂ, f = t • v := by
  refine ⟨fun ⟨E⟩ a b => ⟨E.vec a b, E.exists_eq_smul a b⟩, fun h => ?_⟩
  have key : ∀ a b, ∃ v : Walk adj m a b → ℂ, (∀ i, generator adj W m a b i *ᵥ v = c • v) ∧
      (v = 0 ∨ star v ⬝ᵥ v = 1) ∧ ∀ f : Walk adj m a b → ℂ,
        (∀ i, generator adj W m a b i *ᵥ f = c • f) → ∃ t : ℂ, f = t • v := fun a b => by
    obtain ⟨v, hv⟩ := h a b
    by_cases h0 : ∀ f : Walk adj m a b → ℂ, (∀ i, generator adj W m a b i *ᵥ f = c • f) → f = 0
    · exact ⟨0, fun i => by rw [mulVec_zero, smul_zero], Or.inl rfl, fun f hf =>
        ⟨0, by rw [h0 f hf, smul_zero]⟩⟩
    · push Not at h0
      obtain ⟨f, hf, hf0⟩ := h0
      have hn : star f ⬝ᵥ f = ((∑ p, ‖f p‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun p _ => by
          rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hpos : 0 < ∑ p, ‖f p‖ ^ 2 := by
        obtain ⟨p, hp⟩ := Function.ne_iff.1 hf0
        exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨p, Finset.mem_univ _, by positivity⟩
      obtain ⟨s, hs0, hs⟩ : ∃ s : ℂ, s ≠ 0 ∧ star s * s * (star f ⬝ᵥ f) = 1 := by
        refine ⟨((Real.sqrt (∑ p, ‖f p‖ ^ 2))⁻¹ : ℝ), ?_, ?_⟩
        · exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
        · rw [hn, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt hpos.le, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
            Complex.ofReal_one]
      refine ⟨s • f, fun i => by rw [mulVec_smul, hf, smul_comm], Or.inr ?_, fun g hg => ?_⟩
      · rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs]
      · obtain ⟨t, rfl⟩ := hv f hf
        obtain ⟨t', rfl⟩ := hv g hg
        have ht : t ≠ 0 := fun h' => hf0 (by rw [h', zero_smul])
        exact ⟨t' * t⁻¹ * s⁻¹, by
          rw [smul_smul, smul_smul, inv_mul_cancel_right₀ hs0, inv_mul_cancel_right₀ ht]⟩
  choose v hv using key
  exact ⟨⟨v, fun a b => (hv a b).1, fun a b => (hv a b).2.1, fun a b => (hv a b).2.2⟩⟩

/-- Property. The braid in which `m` strands cross `m` strands acts on the walks of two steps of the
fused model by the fused weights. -/
theorem blockCrossing_mulVec_join (h : ∀ x y, IsUnitaryBraided adj W (m + m) x y)
    (E : FusedEdges adj W m c) (l d r : V) :
    (braidRep (h l r) (Braid.blockCrossing m m) : Matrix _ _ ℂ) *ᵥ E.join l d r =
      ∑ u, fusedWeight h E l d r u • E.join l u r :=
  braidRep_blockCrossing_mulVec_join h E l d r

/-- Property. The fused weights are unitary: for given corners on the left and on the right, the
columns of the matrix of the weights that belong to walks of the fused model are orthonormal. -/
theorem fusedWeight_orthonormal (h : ∀ x y, IsUnitaryBraided adj W (m + m) x y)
    (E : FusedEdges adj W m c) (l d d' r : V)
    [Decidable (d = d' ∧ E.vec l d ≠ 0 ∧ E.vec d r ≠ 0)] :
    ∑ u, star (fusedWeight h E l d r u) * fusedWeight h E l d' r u =
      if d = d' ∧ E.vec l d ≠ 0 ∧ E.vec d r ≠ 0 then 1 else 0 :=
  sum_star_fusedWeight_mul h E l d d' r

/-- Example. The path model of Aharonov, Jones and Landau on the vertices `1, …, r - 1` can be fused
for every number `m` of steps. The vertices `a` and `b` are joined by an edge of the fused model
exactly when the fusion rules of `SU(2)` allow it. -/
theorem exists_fusedEdges_jonesWeight (r : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (∀ x y, IsUnitaryBraided (lineAdj r) (jonesWeight r) (m + m) x y) ∧
      ∃ E : FusedEdges (lineAdj r) (jonesWeight r) m (JonesRep.kauffmanA r)⁻¹, ∀ a b : Fin r,
        E.vec a b ≠ 0 ↔ 0 < (a : ℕ) ∧ 0 < (b : ℕ) ∧ ((a : ℕ) + b + m) % 2 = 0 ∧ (a : ℕ) ≤ b + m ∧
          (b : ℕ) ≤ a + m ∧ m + 2 ≤ (a : ℕ) + b ∧ (a : ℕ) + b + m + 2 ≤ 2 * r :=
  ⟨forall_isUnitaryBraided_jonesWeight r _, jonesEdges r hm,
    fun _ _ => jonesEdges_vec_ne_zero_iff hm⟩

end Published3.FaceModel
