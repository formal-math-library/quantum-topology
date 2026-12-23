/-
Tests of the principal graph of a λ-lattice of commuting squares.
-/
import Canon.LambdaLattice.PrincipalGraph.Sanity
import Canon.Lemmas.Published5.LatticePrincipalGraph
import Canon.Lemmas.Published5.WeightedPrincipalGraph
import Canon.Lemmas.SmallIndexSubfactors.Foundations.TowerGraphs
import Canon.Published5.LatticePrincipalGraph

/-!
# Tests of the principal graph of a λ-lattice without a trace

* For a λ-lattice with a trace it is the principal graph of that λ-lattice.
* The principal graph of a standard invariant of an inclusion `N ⊆ M` of factors of type II₁ of
  finite index is the principal graph that is read off the relative commutants in a Jones tower of
  `N ⊆ M`, whether or not the inclusion is extremal.
* Isomorphic λ-lattices have isomorphic principal graphs.
* Two minimal projections of `A 0 k` give one vertex exactly when they lie in one simple summand.
* The base vertex is the only one of depth zero, edges join consecutive depths, and the number of
  edges does not depend on the minimal projections that stand for the vertices.
* The weighted tensor lattices, which carry no trace preserved by their expectations unless the
  weights are equal, have the graph with two vertices and a double edge.
-/

namespace Published5.LatticePrincipalGraphSanity

open LambdaLattice (IsMinimalProjection ProjectionEquiv)
open Module Subfactor

universe u v

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {𝔅 : Type v} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-! ### Links -/

/-- For a λ-lattice with a trace it is the principal graph of that λ-lattice. -/
theorem eq_principalGraph (L : LambdaLattice 𝔄) :
    latticePrincipalGraph L.toCommutingSquareLattice = L.principalGraph :=
  rfl

/-- Isomorphic λ-lattices have isomorphic principal graphs. -/
theorem isomorphic {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    (h : L.Isomorphic L') : (latticePrincipalGraph L).Isomorphic (latticePrincipalGraph L') := by
  obtain ⟨φ, hφ, he, -, -⟩ := h
  refine SmallIndexSubfactors.projectionGraph_isomorphic (φ : 𝔄 →⋆ₐ[ℂ] 𝔅) φ.injective
    (fun k => ?_) he (fun i j hij => L'.alg_mono 0 i 0 j le_rfl hij) _ _
  ext y
  refine ⟨?_, fun hy => ⟨φ.symm y, (hφ 0 k _).2 (by simpa using hy), by simp⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact (hφ 0 k x).1 hx

/-- **The principal graph of a standard invariant** of `N ⊆ M` is the principal graph in any Jones
tower of `N ⊆ M`: that of the relative commutants `(T 0)' ∩ T k` and the Jones projections. -/
theorem isomorphic_principalGraphOfTower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    {G : CommutingSquareLattice 𝔄} (h : IsStandardInvariant N M G) {T : ℕ → StarSubalgebra ℂ 𝔅}
    {e : ℕ → 𝔅} {tr : 𝔅 →ₗ[ℂ] ℂ} (hT : IsJonesTower N M T e tr) :
    (latticePrincipalGraph G).Isomorphic (principalGraphOfTower hT) := by
  obtain ⟨ψ, hψ, halg, he⟩ := SmallIndexSubfactors.exists_starAlgHom_of_standardInvariant h hT
  exact SmallIndexSubfactors.projectionGraph_isomorphic ψ hψ (halg 0) he
    (SmallIndexSubfactors.monotone_relativeCommutant_add hT 0) (isMinimalProjection_one G)
    (isMinimalProjection_one_of_isJonesTower hT)

/-! ### Vertices and edges -/

/-- The vertices are the simple summands: two minimal projections `p` and `q` of `A 0 k` give the
same vertex exactly when they lie in one summand, that is, when `p * x * q ≠ 0` for some `x` in
`A 0 k`. -/
theorem mk_eq_mk_iff (L : CommutingSquareLattice 𝔄) (k : ℕ)
    (p q : {p : 𝔄 // IsMinimalProjection (L.alg 0 k) p ∧
      p ∉ projectionIdeal (fun k => L.alg 0 k) L.e k}) :
    (⟨k, Quot.mk _ p⟩ : LatticePrincipalVertex L) = ⟨k, Quot.mk _ q⟩ ↔
      ∃ x ∈ L.alg 0 k, p.1 * x * q.1 ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨x, hx, h⟩ => ?_⟩
  · have hp := projectionEquiv_quot_out (fun k => L.alg 0 k) L.e k p
    rw [eq_of_heq (Sigma.mk.inj h).2] at hp
    obtain ⟨v, hv, h1, h2⟩ := hp.symm.trans p.2.1.2.1.isIdempotentElem q.2.1.2.1.isIdempotentElem
      (projectionEquiv_quot_out (fun k => L.alg 0 k) L.e k q)
    refine ⟨star v, star_mem hv, fun h0 => p.2.1.2.2.1 ?_⟩
    have h3 : p.1 * star v * q.1 * v = p.1 * (p.1 * p.1) := by
      simp only [← h2, mul_assoc]
      rw [h1, ← mul_assoc (star v), h1]
    rwa [h0, zero_mul, p.2.1.2.1.isIdempotentElem.eq, p.2.1.2.1.isIdempotentElem.eq, eq_comm] at h3
  · obtain ⟨φ, hφ⟩ := LatticeGraph.exists_functional L k
    have h1 := LatticeGraph.projectionEquiv_of_mul_mul_ne_zero φ hφ p.2.1 q.2.1 hx h
    exact congrArg (Sigma.mk k) (Quot.sound h1.symm)

/-- The base vertex is the only vertex of depth zero. -/
theorem eq_base (L : CommutingSquareLattice 𝔄) (v : LatticePrincipalVertex L) (hv : v.1 = 0) :
    v = (latticePrincipalGraph L).base := by
  have := L.nontrivial
  obtain ⟨k, q⟩ := v
  obtain rfl : k = 0 := hv
  induction q using Quot.ind with
  | _ p =>
    refine congrArg (Sigma.mk 0) (congrArg (Quot.mk _) (Subtype.ext ?_))
    obtain ⟨⟨hmem, hproj, hne, -⟩, -⟩ := p.2
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 ((L.alg_eq_bot 0 0 le_rfl).le hmem)
    have h : c * c = c := (algebraMap ℂ 𝔄).injective <| by
      rw [map_mul, hc]
      exact hproj.isIdempotentElem
    have hc0 : c ≠ 0 := fun h0 => hne (by rw [← hc, h0, map_zero])
    rw [← hc, mul_left_cancel₀ hc0 (h.trans (mul_one c).symm), map_one]

/-- Edges join vertices of consecutive depths only. -/
theorem adj_eq_zero (L : CommutingSquareLattice 𝔄) {v w : LatticePrincipalVertex L}
    (h : w.1 ≠ v.1 + 1) (h' : v.1 ≠ w.1 + 1) : (latticePrincipalGraph L).adj v w = 0 :=
  (if_neg h).trans (if_neg h')

/-- The number of edges between the vertices of `p` and of `q` is the dimension of
`p * A 0 (k + 1) * q`, whichever minimal projections are taken in the two classes. -/
theorem adj_mk (L : CommutingSquareLattice 𝔄) (k : ℕ)
    (p : {p : 𝔄 // IsMinimalProjection (L.alg 0 k) p ∧
      p ∉ projectionIdeal (fun k => L.alg 0 k) L.e k})
    (q : {q : 𝔄 // IsMinimalProjection (L.alg 0 (k + 1)) q ∧
      q ∉ projectionIdeal (fun k => L.alg 0 k) L.e (k + 1)}) :
    (latticePrincipalGraph L).adj ⟨k, Quot.mk _ p⟩ ⟨k + 1, Quot.mk _ q⟩ =
      finrank ℂ (projectionCorner (fun k => L.alg 0 k) (k + 1) p.1 q.1) :=
  (if_pos rfl).trans (finrank_projectionCorner_congr
    (fun i j hij => L.alg_mono 0 i 0 j le_rfl hij) (Nat.le_succ k)
    (Quot.out (Quot.mk _ p)).2.1.2.1.isIdempotentElem p.2.1.2.1.isIdempotentElem
    (Quot.out (Quot.mk _ q)).2.1.2.1.isIdempotentElem q.2.1.2.1.isIdempotentElem
    (projectionEquiv_quot_out (fun k => L.alg 0 k) L.e k p)
    (projectionEquiv_quot_out (fun k => L.alg 0 k) L.e (k + 1) q))

/-! ### Lattices without a trace -/

/-- The graph depends on the Jones projections only through the ideals that they generate. -/
theorem isomorphic_of_projectionIdeal_eq {A : ℕ → StarSubalgebra ℂ 𝔄} {e e' : ℕ → 𝔄}
    (h : IsMinimalProjection (A 0) 1 ∧ (1 : 𝔄) ∉ projectionIdeal A e 0)
    (h' : IsMinimalProjection (A 0) 1 ∧ (1 : 𝔄) ∉ projectionIdeal A e' 0)
    (H : projectionIdeal A e = projectionIdeal A e') :
    (projectionGraph A e h).Isomorphic (projectionGraph A e' h') := by
  let G (I : ℕ → Submodule ℂ 𝔄) (h : IsMinimalProjection (A 0) 1 ∧ (1 : 𝔄) ∉ I 0) :
      PointedGraph (Σ k : ℕ, Quot fun p q : {p : 𝔄 // IsMinimalProjection (A k) p ∧ p ∉ I k} =>
        ProjectionEquiv (A k) p.1 q.1) :=
    { adj v w :=
        if w.1 = v.1 + 1 then finrank ℂ (projectionCorner A w.1 v.2.out.1 w.2.out.1)
        else if v.1 = w.1 + 1 then finrank ℂ (projectionCorner A v.1 w.2.out.1 v.2.out.1)
        else 0
      adj_comm v w := by
        split_ifs <;> first | rfl | omega
      base := ⟨0, Quot.mk _ ⟨1, h⟩⟩ }
  have key : ∀ (I I' : ℕ → Submodule ℂ 𝔄) h h', I = I' → (G I h).Isomorphic (G I' h') := by
    rintro I _ h h' rfl
    exact ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
  exact key _ _ h h' H

/-- **The principal graph of a weighted tensor lattice** has two vertices, joined by two edges. -/
theorem isomorphic_weighted {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (latticePrincipalGraph (CommutingSquareLattice.weighted t ht ht')).Isomorphic
      ({ adj := fun v w => if v = w then 0 else 2
         adj_comm := fun _ _ => if_congr eq_comm rfl rfl
         base := 0 } : PointedGraph (Fin 2)) := by
  have h : (latticePrincipalGraph (CommutingSquareLattice.weighted t ht ht')).Isomorphic
      (LambdaLattice.tensorLattice 2).principalGraph :=
    isomorphic_of_projectionIdeal_eq _ _ (LatticeGraph.projectionIdeal_weighted ht ht')
  exact isomorphic_trans h (LambdaLattice.tensorLattice_principalGraph_isomorphic 2)

/-- The norm of that graph is `2`. -/
theorem graphNorm_weighted {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (latticePrincipalGraph (CommutingSquareLattice.weighted t ht ht')).graphNorm = 2 :=
  LatticeGraph.graphNorm_weighted ht ht' _

/-- **At finite depth the squared norm need not be `d²` without a trace.** A weighted tensor lattice
is standard, its principal graph is finite, and the squared norm is `d²` only if the two weights are
equal, which is also the only case with a trace that all the expectations preserve. -/
theorem weighted_finite_and_sq_graphNorm {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (CommutingSquareLattice.weighted t ht ht').IsStandard ∧
      Finite (LatticePrincipalVertex (CommutingSquareLattice.weighted t ht ht')) ∧
      ((latticePrincipalGraph (CommutingSquareLattice.weighted t ht ht')).graphNorm ^ 2 =
          ENNReal.ofReal ((CommutingSquareLattice.weighted t ht ht').modulus ^ 2) ↔ t = 1 / 2) ∧
      ((∃ tr, (CommutingSquareLattice.weighted t ht ht').IsTrace tr) ↔ t = 1 / 2) := by
  obtain ⟨f, -, -⟩ := isomorphic_weighted ht ht'
  refine ⟨CommutingSquareLattice.weighted_isStandard ht ht', Finite.of_equiv _ f.symm, ?_,
    CommutingSquareLattice.exists_isTrace_weighted_iff ht ht'⟩
  have h0 : 0 < t * (1 - t) := mul_pos ht (by linarith)
  rw [graphNorm_weighted, CommutingSquareLattice.weighted_modulus, inv_pow, Real.sq_sqrt h0.le,
    show (2 : ENNReal) ^ 2 = ENNReal.ofReal 4 by norm_num,
    ENNReal.ofReal_eq_ofReal_iff (by norm_num) (inv_nonneg.2 h0.le)]
  refine ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩
  have h1 : 4 * (t * (1 - t)) = 1 := by rw [h, inv_mul_cancel₀ h0.ne']
  have h2 : (t - 1 / 2) ^ 2 = 0 := by linarith
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h2]

end Published5.LatticePrincipalGraphSanity
