import Canon.Other.Proofs.Lemmas.Skein.LocalizedGrading
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Seed

/-!
# The localised skein algebra in the torus of a triangulation

If every boundary class normalises the Muller algebra, each element of the localised skein algebra
is a left fraction of it, so an extension of an injective homomorphism is injective. For an
embedding in the torus of a triangulation that sends boundary curves to boundary generators this
holds, as links are homogeneous for the endpoint grading.

## Main results

* `Canon.MarkedSurface.injective_of_comp_toLocalized`;
* `Canon.IdealTriangulation.exists_injective_localized`;
* `Canon.IdealTriangulation.IsTriangulationSeed.exists_injective_localized`.
-/

noncomputable section

open Matrix

namespace Canon

namespace MarkedSurface

variable {S : MarkedSurface} {R : Type*} [CommRing R] {v : Rˣ}

/-- If the classes of boundary curves normalise the Muller algebra, every element of the localised
skein algebra is a left fraction whose denominator normalises too. -/
theorem exists_mul_eq_toLocalized
    (hn : ∀ L : Link S, L.IsBoundaryCurve → ∀ a, ∃ a',
      MullerAlgebra.mk R v L * a = a' * MullerAlgebra.mk R v L)
    (z : LocalizedSkeinAlgebra S R v) :
    ∃ s, IsUnit (MullerAlgebra.toLocalized R v s) ∧ (∀ a, ∃ a', s * a = a' * s) ∧
      ∃ a, MullerAlgebra.toLocalized R v s * z = MullerAlgebra.toLocalized R v a := by
  obtain ⟨w, rfl⟩ : ∃ w, LocalizedSkeinAlgebra.ofFree S R v w = z :=
    RingQuot.mkAlgHom_surjective R _ z
  set F := MullerAlgebra.toLocalized (S := S) R v
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    exact ⟨1, by simp, fun a => ⟨a, by simp⟩, algebraMap R _ r, by simp [F]⟩
  | grade1 x =>
    obtain x | ⟨L, hL⟩ := x
    · exact ⟨1, by simp, fun a => ⟨a, by simp⟩, x, by rw [map_one, one_mul]; rfl⟩
    · refine ⟨MullerAlgebra.mk R v L, isUnit_toLocalized_boundaryCurve L hL, hn L hL, 1, ?_⟩
      exact ((map_mul (LocalizedSkeinAlgebra.ofFree S R v) _ _).symm.trans
        ((LocalizedSkeinAlgebra.ofFree_rel
          (.inr (.inr (.inr (.inl ⟨⟨L, hL⟩, rfl, rfl⟩))))).trans (map_one _))).trans
          (map_one F).symm
  | mul x y hx hy =>
    obtain ⟨s, hs, hsn, a, ha⟩ := hx
    obtain ⟨t, ht, htn, b, hb⟩ := hy
    obtain ⟨a', ha'⟩ := htn a
    refine ⟨t * s, by rw [map_mul]; exact ht.mul hs, fun c => ?_, a' * b, ?_⟩
    · obtain ⟨c', hc⟩ := hsn c
      obtain ⟨c'', hc'⟩ := htn c'
      exact ⟨c'', by rw [mul_assoc, hc, ← mul_assoc, hc', mul_assoc]⟩
    · simp only [map_mul, mul_assoc]
      rw [← mul_assoc (F s), ha, ← mul_assoc (F t), ← map_mul F t a, ha', map_mul, mul_assoc, hb]
  | add x y hx hy =>
    obtain ⟨s, hs, hsn, a, ha⟩ := hx
    obtain ⟨t, ht, htn, b, hb⟩ := hy
    obtain ⟨s', hs'⟩ := htn s
    refine ⟨t * s, by rw [map_mul]; exact ht.mul hs, fun c => ?_, t * a + s' * b, ?_⟩
    · obtain ⟨c', hc⟩ := hsn c
      obtain ⟨c'', hc'⟩ := htn c'
      exact ⟨c'', by rw [mul_assoc, hc, ← mul_assoc, hc', mul_assoc]⟩
    · rw [map_add (LocalizedSkeinAlgebra.ofFree S R v), mul_add, map_add F, map_mul F t a,
        map_mul F s' b]
      refine congrArg₂ (· + ·) (by rw [map_mul, mul_assoc, ha]) ?_
      rw [hs', map_mul, mul_assoc, hb]

/-- An extension to the localised skein algebra of an injective homomorphism is injective if the
classes of boundary curves normalise the Muller algebra. -/
theorem injective_of_comp_toLocalized {A : Type*} [Ring A] [Algebra R A]
    (hn : ∀ L : Link S, L.IsBoundaryCurve → ∀ a, ∃ a',
      MullerAlgebra.mk R v L * a = a' * MullerAlgebra.mk R v L)
    (e : LocalizedSkeinAlgebra S R v →ₐ[R] A)
    (he : Function.Injective (e.comp (MullerAlgebra.toLocalized R v))) : Function.Injective e := by
  refine (injective_iff_map_eq_zero e).2 fun z hz => ?_
  obtain ⟨s, hs, -, a, ha⟩ := exists_mul_eq_toLocalized hn z
  have ha0 : a = 0 := he <| by
    rw [AlgHom.comp_apply, ← ha, map_mul, hz, mul_zero, map_zero]
  rw [ha0, map_zero] at ha
  exact hs.mul_right_eq_zero.1 ha

end MarkedSurface

namespace IdealTriangulation

open MarkedSurface BasedQuantumTorus

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The endpoint degree of a vector of exponents at the edges. -/
def edgeDegree : (Fin T.numEdges → ℤ) →+ (S.carrier →₀ ℤ) :=
  (Fintype.linearCombination ℤ fun i =>
    Finsupp.single ((T.edge i).toFun 0) (1 : ℤ) +
      Finsupp.single ((T.edge i).toFun 1) 1).toAddMonoidHom

lemma edgeDegree_single (i : Fin T.numEdges) :
    T.edgeDegree (Pi.single i 1) =
      Finsupp.single ((T.edge i).toFun 0) (1 : ℤ) + Finsupp.single ((T.edge i).toFun 1) 1 := by
  simp [edgeDegree, Fintype.linearCombination_apply_single]

variable {T}

/-- A link on an edge has the endpoint degree of the edge. -/
lemma IsEdgeLink.intDegree_eq {i : Fin T.numEdges} {L : Link S} (h : T.IsEdgeLink i L) :
    L.toCurveDiagram.intDegree = T.edgeDegree (Pi.single i 1) := by
  classical
  obtain ⟨⟨hn, -, harc⟩, hH⟩ := h
  let j : Fin L.numCurves := ⟨0, by omega⟩
  have huniv : (Finset.univ : Finset (Fin L.numCurves)) = {j} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun x _ => Fin.ext (by omega)⟩
  obtain ⟨b, H, -, h0, h1, hends, -⟩ := hH j
  have e0 : L.curve j 0 = (T.edge i).toFun (bif b then 1 else 0) := by
    rw [← (hends 1 (Set.right_mem_Icc.2 zero_le_one)).1, h1 0 (Set.left_mem_Icc.2 zero_le_one)]
    cases b <;> simp
  have e1 : L.curve j 1 = (T.edge i).toFun (bif b then 0 else 1) := by
    rw [← (hends 1 (Set.right_mem_Icc.2 zero_le_one)).2, h1 1 (Set.right_mem_Icc.2 zero_le_one)]
    cases b <;> simp
  have hends : L.ends = Finset.univ := Finset.filter_true_of_mem fun a _ => (harc a.1).1
  simp only [edgeDegree_single, CurveDiagram.intDegree, CurveDiagram.endDegree,
    CurveDiagram.endPoint]
  rw [Finset.sum_coe_sort L.ends fun a => Finsupp.single (L.curve a.1 (endParam a.2)) 1, hends,
    Fintype.sum_prod_type, huniv, Finset.sum_singleton, Fintype.sum_bool]
  simp only [endParam, cond_true, cond_false, e0, e1,
    Finsupp.mapRange_add (f := (Nat.cast : ℕ → ℤ)) (hf := Nat.cast_zero) Nat.cast_add,
    Finsupp.mapRange_single, Nat.cast_one]
  cases b <;> simp [add_comm]

variable (T) {k : Type*} [CommRing k] {v : kˣ}
  {φ : MullerAlgebra S k v →ₐ[k] BasedQuantumTorus v T.gluing.orientationMatrix}

/-- An embedding of the Muller algebra in the torus of the triangulation that sends edges to
generators and boundary curves to generators with degree-only pairing extends to an embedding of
the localised skein algebra. -/
theorem exists_injective_localized (hφ : Function.Injective φ)
    (hlink : ∀ i, ∃ L, T.IsEdgeLink i L)
    (hval : ∀ i L, T.IsEdgeLink i L →
      φ (MullerAlgebra.mk k v L) = gen v T.gluing.orientationMatrix i)
    (hbdry : ∀ L : Link S, L.IsBoundaryCurve → ∃ (i : Fin T.numEdges) (c : kˣ),
      φ (MullerAlgebra.mk k v L) = (c : k) • gen v T.gluing.orientationMatrix i ∧
      ∀ a, T.edgeDegree a = 0 → (T.gluing.orientationMatrix *ᵥ a) i = 0) :
    ∃ ψ : LocalizedSkeinAlgebra S k v →ₐ[k] BasedQuantumTorus v T.gluing.orientationMatrix,
      Function.Injective ψ ∧ ψ.comp (MullerAlgebra.toLocalized k v) = φ := by
  classical
  obtain ⟨δ₀, hδ₀⟩ := MullerAlgebra.exists_endGrading S v
  let δ : MullerAlgebra S k v →ₐ[k] AddMonoidAlgebra (MullerAlgebra S k v) (S.carrier →₀ ℤ) :=
    (AddMonoidAlgebra.mapDomainAlgHom k _
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))).comp δ₀
  have hδ : ∀ L, δ (MullerAlgebra.mk k v L) =
      AddMonoidAlgebra.single L.toCurveDiagram.intDegree (MullerAlgebra.mk k v L) := fun L => by
    simp [δ, hδ₀, CurveDiagram.intDegree]
  choose L hL using hlink
  have hu : ∀ L' : Link S, L'.IsBoundaryCurve → IsUnit (φ (MullerAlgebra.mk k v L')) :=
    fun L' hL' => by
      obtain ⟨i, c, hc, -⟩ := hbdry L' hL'
      rw [hc, Algebra.smul_def]
      exact (c.isUnit.map _).mul (isUnit_monomial v _ _)
  refine ⟨liftLocalized φ hu, injective_of_comp_toLocalized (fun M hM a => ?_) _ ?_,
    AlgHom.ext (liftLocalized_toLocalized φ hu)⟩
  · obtain ⟨i, c, hc, hdeg⟩ := hbdry M hM
    obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (mullerRelation S k v) a
    induction w using FreeAlgebra.induction with
    | grade0 r => exact ⟨algebraMap k _ r, by rw [AlgHom.commutes, Algebra.commutes]⟩
    | grade1 L' =>
      have hD : ∀ a, T.edgeDegree a = 0 → (T.gluing.orientationMatrix *ᵥ a) i =
          (a ᵥ* T.gluing.orientationMatrix) i := fun a ha => by
        have h : T.gluing.orientationMatrixᵀ = -T.gluing.orientationMatrix :=
          Matrix.ext fun x y => T.gluing.orientationMatrix_skew y x
        rw [← mulVec_transpose, h, neg_mulVec, Pi.neg_apply, hdeg a ha, neg_zero]
      obtain ⟨n, hn⟩ := exists_gen_mul_eq_smul_mul_gen (u := v) T.edgeDegree i hD
        L'.toCurveDiagram.intDegree
      refine ⟨((v ^ n : kˣ) : k) • MullerAlgebra.mk k v L', hφ ?_⟩
      have h := hn _ (mem_span_monomial_of_grading T.edgeDegree hφ
        (fun j => hval j _ (hL j)) (fun j => by rw [hδ, (hL j).intDegree_eq]) (hδ L'))
      simp only [map_mul, map_smul, hc, smul_mul_assoc, mul_smul_comm]
      erw [h]
      exact smul_comm _ _ _
    | mul x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' * y', by rw [map_mul, ← mul_assoc, hx', mul_assoc, hy', mul_assoc]⟩
    | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by rw [map_add, mul_add, hx', hy', add_mul]⟩
  · rwa [show (liftLocalized φ hu).comp (MullerAlgebra.toLocalized k v) = φ from
      AlgHom.ext (liftLocalized_toLocalized φ hu)]

variable {T} {D : Type*} [DivisionRing D] [Algebra k D] {ι : MullerAlgebra S k v →ₐ[k] D}
  {Q : QuantumSeed v D T.gluing.interiorEdges}

/-- In a division ring with a seed of the triangulation the localised skein algebra embeds in the
torus of the seed. -/
theorem IsTriangulationSeed.exists_injective_localized (hQ : T.IsTriangulationSeed ι Q)
    (hφ : Function.Injective φ)
    (hval : ∀ i L, T.IsEdgeLink i L →
      φ (MullerAlgebra.mk k v L) = gen v T.gluing.orientationMatrix i)
    (hbdry : ∀ L : Link S, L.IsBoundaryCurve → ∃ (i : Fin T.numEdges) (c : kˣ),
      φ (MullerAlgebra.mk k v L) = (c : k) • gen v T.gluing.orientationMatrix i ∧
      ∀ a, T.edgeDegree a = 0 → (T.gluing.orientationMatrix *ᵥ a) i = 0) :
    ∃ e : LocalizedSkeinAlgebra S k v →ₐ[k] D, Function.Injective e ∧
      e.comp (MullerAlgebra.toLocalized k v) = ι ∧ e.range ≤ Q.laurentTorus := by
  obtain ⟨ψ, hψ, hψφ⟩ :=
    T.exists_injective_localized hφ (fun i => (hQ.2.2.2 i).1) hval hbdry
  obtain ⟨g, hg, hgM, hι⟩ := hQ.exists_comp_eq hφ hval
  refine ⟨g.comp ψ, hg.comp hψ, by rw [AlgHom.comp_assoc, hψφ, hι], ?_⟩
  rintro _ ⟨x, rfl⟩
  change g (ψ x) ∈ Q.laurentTorus
  generalize ψ x = y
  induction y using BasedQuantumTorus.induction_on with
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | monomial a => rw [hgM]; exact Submodule.subset_span ⟨a, rfl⟩
  | mul y z hy hz => rw [map_mul]; exact mul_mem hy hz
  | add y z hy hz => rw [map_add]; exact add_mem hy hz

end IdealTriangulation

end Canon
