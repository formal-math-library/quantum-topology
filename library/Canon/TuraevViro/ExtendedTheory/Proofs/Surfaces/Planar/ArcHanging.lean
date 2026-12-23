/-
The circles of spines of surfaces cut through loops and arcs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.HangingCircle
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ArcSpines

/-!
# The circles of spines from loops and arcs

In a surface cut through loops and arcs the sides of the disc at a loop are the steps of the loop.
As the arcs meet the loops at their starts only, the rest of a spine of loops and arcs meets the
disc at its marked vertex alone, when one of its arcs ends there.

## Main results

* `TuraevViro.Surfaces.IsCutThrough.face_disc_subset`: the sides of a disc are steps of its loop.
* `TuraevViro.Surfaces.IsCutThrough.isHangingCircle`: **the circle of a disc is met at its mark.**
-/

open Function Set BordismB PreAbstractSimplicialComplex ShortProofs.TuraevViroExtended
open CombinatorialMapB
open scoped Manifold

noncomputable section

namespace TuraevViro.Surfaces.IsCutThrough

variable {n k N : ℕ} {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {ℓ : Fin n → ℝ → M.carrier} {γ : Fin k → ℝ → S.carrier} {κ : Type} {q : κ → M.carrier}
  {U : SurfaceTriangulation false S q} {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k → ℕ → Fin U.triangulation.numVertices}
  (hcut : IsCutThrough U ℓ γ N φ v) (hℓ : IsCircleLoops ℓ) {x : κ} {j : Fin n}

include hcut hℓ

/-- **The sides of a disc are steps of its loop.** -/
theorem face_disc_subset (hN0 : 0 < N)
    (hx : U.closure.toMap.vert (U.closure.base.1 (Sum.inr x)) ∈
      range fun a => φ (finProdFinEquiv (j, a)))
    {z : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hz : U.closure.toMap.face z = Sum.inr x) :
    ∃ a, z.1 = (φ (finProdFinEquiv (j, a)), φ (finProdFinEquiv (j, stepSucc a))) ∨
      z.1 = (φ (finProdFinEquiv (j, stepSucc a)), φ (finProdFinEquiv (j, a))) := by
  -- a side starting on the loop is a step of it
  have key : ∀ {z : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart},
      U.closure.toMap.face z = Sum.inr x → z.1.1 ∈ range (fun a => φ (finProdFinEquiv (j, a))) →
      ∃ a, z.1 = (φ (finProdFinEquiv (j, a)), φ (finProdFinEquiv (j, stepSucc a))) ∨
        z.1 = (φ (finProdFinEquiv (j, stepSucc a)), φ (finProdFinEquiv (j, a))) := by
    rintro z hz ⟨b, hb⟩
    obtain ⟨j', a, e⟩ := hcut.exists_step_of_onCircles hℓ hN0
      ((onCircles_pair_iff z).2 (Or.inl ⟨x, hz⟩))
    obtain rfl : j = j' := by
      rcases e with e | e <;>
        exact (Prod.ext_iff.1 (finProdFinEquiv.injective (hcut.strictMono.injective
          (hb.trans (congrArg Prod.fst e))))).1
    exact ⟨a, e⟩
  refine key hz ?_
  obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq
    ((U.closure.toMap.face_eq_iff _ _).1 ((U.closure.base.2 (Sum.inr x)).trans hz.symm))
  subst hm
  induction m with
  | zero => exact hx
  | succ m ih =>
    have hf : U.closure.toMap.face (((U.closure.toMap.rot⁻¹ * U.closure.toMap.flip) ^ m)
        (U.closure.base.1 (Sum.inr x))) = Sum.inr x :=
      ((U.closure.toMap.face_eq_iff _ _).2 ⟨(m : ℤ), by rw [zpow_natCast]⟩).symm.trans
        (U.closure.base.2 _)
    have hv := vert_next U.closure.toMap (((U.closure.toMap.rot⁻¹ * U.closure.toMap.flip) ^ m)
      (U.closure.base.1 (Sum.inr x)))
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine mem_of_eq_of_mem hv ?_
    obtain ⟨a, e | e⟩ := key hf (ih hf)
    exacts [⟨_, (congrArg Prod.snd e).symm⟩, ⟨_, (congrArg Prod.snd e).symm⟩]

variable {st en : Fin k → Fin n} (hap : IsApart φ v st en) (hN : 2 < N) {A : Finset (Fin k)}
include hap hN

/-- **The circle of a disc is met at its mark alone** by a spine with an arc that ends there. -/
theorem isHangingCircle
    (hx : U.closure.toMap.vert (U.closure.base.1 (Sum.inr x)) =
      φ (finProdFinEquiv (j, ⟨0, by omega⟩)))
    (hA : ∃ i ∈ A, st i = j ∨ en i = j) :
    IsHangingCircle U.closure.toMap (spineEdges U φ v A) (Sum.inr x)
      (φ (finProdFinEquiv (j, ⟨0, by omega⟩))) := by
  have h0 : 0 < N := by omega
  have hsub := fun {z} hz => face_disc_subset hcut hℓ h0 (x := x) (j := j) ⟨_, hx.symm⟩ (z := z) hz
  have hnot : ∀ {z}, U.closure.toMap.face z = Sum.inr x →
      U.closure.toMap.face (U.closure.toMap.flip z) ≠ Sum.inr x := fun {z} hz h => by
    obtain ⟨t, ht⟩ := U.closure.disc_opposite z x hz
    exact Sum.inl_ne_inr (ht.symm.trans h)
  refine ⟨fun d hd => edge_mem_spineEdges.2 (Or.inl ?_), fun d hd => hnot hd,
    fun d d' hd hd' hv => U.closure.disc_vertex_inj d d' x x hd hd' hv,
    ⟨_, U.closure.base.2 _, hx⟩, fun z d hz hne hv hd => ?_, ?_⟩
  · obtain ⟨a, e⟩ := hsub hd
    exact ⟨j, a, e⟩
  · -- the two sides at the vertex and its two neighbours on the loop
    let w := U.closure.toMap.flip (U.closure.toMap.rot z)
    have hwv : w.1.2 = z.1.1 :=
      (congrArg U.closure.toMap.vert (U.closure.toMap.flip_flip (U.closure.toMap.rot z))).trans
        (vert_rot_eq U.closure.toMap z)
    have hw : U.closure.toMap.face w = Sum.inr x :=
      ((U.closure.toMap.face_eq_iff _ _).2 ⟨1, by rw [zpow_one, next_flip_rot]⟩).trans hz
    have hwz : w.1.1 ≠ z.1.2 := fun e => by
      have hz' : z = U.closure.toMap.flip w := Subtype.ext (Prod.ext hwv.symm e.symm)
      exact hnot hw (hz' ▸ hz)
    obtain ⟨a, hza⟩ : ∃ a, z.1.1 = φ (finProdFinEquiv (j, a)) := by
      obtain ⟨a, e | e⟩ := hsub hz <;> exact ⟨_, congrArg Prod.fst e⟩
    have hstep : ∀ b, φ (finProdFinEquiv (j, b)) = z.1.1 → b = a := fun b e =>
      (Prod.ext_iff.1 (finProdFinEquiv.injective (hcut.strictMono.injective (e.trans hza)))).2
    obtain ⟨a', ha'⟩ := stepSucc_bijective.2 a
    let nb : Finset (Fin U.triangulation.numVertices) :=
      {φ (finProdFinEquiv (j, stepSucc a)), φ (finProdFinEquiv (j, a'))}
    -- an end of a step of the loop at the vertex is a neighbour
    have hnb : ∀ {p : Fin U.triangulation.numVertices × Fin U.triangulation.numVertices} {b},
        p = (φ (finProdFinEquiv (j, b)), φ (finProdFinEquiv (j, stepSucc b))) ∨
          p = (φ (finProdFinEquiv (j, stepSucc b)), φ (finProdFinEquiv (j, b))) →
        (p.1 = z.1.1 → p.2 ∈ nb) ∧ (p.2 = z.1.1 → p.1 ∈ nb) := by
      rintro p b (rfl | rfl) <;> refine ⟨fun e => ?_, fun e => ?_⟩ <;>
        simp only [nb, Finset.mem_insert, Finset.mem_singleton]
      · exact Or.inl (by rw [hstep b e])
      · exact Or.inr (by rw [stepSucc_bijective.1 ((hstep _ e).trans ha'.symm)])
      · exact Or.inr (by rw [stepSucc_bijective.1 ((hstep _ e).trans ha'.symm)])
      · exact Or.inl (by rw [hstep b e])
    have hz₂ : z.1.2 ∈ nb := (hnb (hsub hz).choose_spec).1 rfl
    have hw₁ : w.1.1 ∈ nb := (hnb (hsub hw).choose_spec).2 hwv
    have hloop : ∃ b, d.1 = (φ (finProdFinEquiv (j, b)), φ (finProdFinEquiv (j, stepSucc b))) ∨
        d.1 = (φ (finProdFinEquiv (j, stepSucc b)), φ (finProdFinEquiv (j, b))) := by
      have hd₁ : d.1.1 = φ (finProdFinEquiv (j, a)) := (hv : d.1.1 = z.1.1).trans hza
      rcases edge_mem_spineEdges.1 hd with ⟨j', b, e⟩ | ⟨i, -, b, hb, e⟩
      · obtain rfl : j = j' := by
          rcases e with e | e <;>
            exact (Prod.ext_iff.1 (finProdFinEquiv.injective (hcut.strictMono.injective
              (hd₁.symm.trans (congrArg Prod.fst e))))).1
        exact ⟨b, e⟩
      · exfalso
        refine hne ((show z.1.1 = _ from hza).trans ?_)
        obtain ⟨c, hc, hvc⟩ : ∃ c ≤ N, φ (finProdFinEquiv (j, a)) = v i c := by
          rcases e with e | e
          exacts [⟨b, hb.le, hd₁.symm.trans (congrArg Prod.fst e)⟩,
            ⟨b + 1, hb, hd₁.symm.trans (congrArg Prod.fst e)⟩]
        rcases Nat.eq_zero_or_pos c with rfl | hc0
        · rw [hap.start i h0] at hvc
          obtain ⟨-, rfl⟩ := Prod.ext_iff.1
            (finProdFinEquiv.injective (hcut.strictMono.injective hvc))
          rfl
        rcases hc.lt_or_eq with hlt | rfl
        · exact absurd ⟨_, hvc⟩ (hap.notMem_range i c hc0 hlt)
        · rw [hap.finish i h0] at hvc
          obtain ⟨-, rfl⟩ := Prod.ext_iff.1
            (finProdFinEquiv.injective (hcut.strictMono.injective hvc))
          rfl
    obtain ⟨b, hb⟩ := hloop
    have hd₂ : d.1.2 ∈ nb := (hnb hb).1 hv
    obtain h | h : d.1.2 = z.1.2 ∨ d.1.2 = w.1.1 := by
      simp only [nb, Finset.mem_insert, Finset.mem_singleton] at hz₂ hw₁ hd₂
      rcases hz₂ with e | e <;> rcases hw₁ with e' | e' <;> rcases hd₂ with e'' | e''
      exacts [absurd (e'.trans e.symm) hwz, absurd (e'.trans e.symm) hwz, .inl (e''.trans e.symm),
        .inr (e''.trans e'.symm), .inr (e''.trans e'.symm), .inl (e''.trans e.symm),
        absurd (e'.trans e.symm) hwz, absurd (e'.trans e.symm) hwz]
    · exact Or.inl (by rwa [show d = z from Subtype.ext (Prod.ext hv h)])
    · refine Or.inr ?_
      rwa [show U.closure.toMap.flip d = w from Subtype.ext (Prod.ext h (hv.trans hwv.symm))]
  · obtain ⟨i, hi, hij⟩ := hA
    obtain ⟨d, hd, hdΓ, hoff⟩ : ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.1.1 = φ (finProdFinEquiv (j, ⟨0, h0⟩)) ∧ d.edge ∈ spineEdges U φ v A ∧
          d.1.2 ∉ range φ := by
      rcases hij with e | e
      · obtain ⟨d, hd⟩ := hcut.exists_arc_dart i h0
        refine ⟨d, (congrArg Prod.fst hd).trans ((hap.start i h0).trans (by rw [e])),
          edge_mem_spineEdges.2 (Or.inr ⟨i, hi, 0, h0, Or.inl hd⟩), fun hm => ?_⟩
        exact hap.notMem_range i 1 one_pos (by omega)
          (mem_of_eq_of_mem (congrArg Prod.snd hd).symm hm)
      · obtain ⟨d, hd⟩ := hcut.exists_arc_dart i (show N - 1 < N by omega)
        rw [Nat.sub_add_cancel h0] at hd
        refine ⟨d.swap, (congrArg Prod.snd hd).trans ((hap.finish i h0).trans (by rw [e])),
          edge_mem_spineEdges.2 (Or.inr ⟨i, hi, N - 1, by omega, Or.inr (by
            rw [Nat.sub_add_cancel h0]; exact congrArg Prod.swap hd)⟩), fun hm => ?_⟩
        exact hap.notMem_range i (N - 1) (by omega) (by omega)
          (mem_of_eq_of_mem (congrArg Prod.fst hd).symm hm)
    refine ⟨d, hd, hdΓ, fun hf => ?_, fun hf => ?_⟩
    · obtain ⟨a, e | e⟩ := hsub hf <;> exact hoff ⟨_, (congrArg Prod.snd e).symm⟩
    · obtain ⟨a, e | e⟩ := hsub hf <;> exact hoff ⟨_, (congrArg Prod.fst e).symm⟩

omit hℓ hap hN

/-- The marked vertex of a disc whose point is the start of a loop. -/
theorem marked_eq_of_point (hN0 : 0 < N) (hq : q x = ℓ j 0) :
    U.marked x = φ (finProdFinEquiv (j, ⟨0, hN0⟩)) := by
  obtain ⟨hy, e⟩ := hcut.exists_point_circle j ⟨0, hN0⟩
  obtain ⟨y, hy', hye⟩ := (U.simplex_marked x).ge (Set.mem_singleton _)
  have he : U.triangulation.toHomeomorph ⟨_, hy⟩ = U.triangulation.toHomeomorph y := by
    rw [e, hye, hq, Nat.cast_zero, zero_div]
  by_contra hne
  have h1 : (y : Fin U.triangulation.numVertices → ℝ) (φ (finProdFinEquiv (j, ⟨0, hN0⟩))) = 0 :=
    hy'.2 _ (Finset.notMem_singleton.2 (Ne.symm hne))
  rw [← U.triangulation.toHomeomorph.injective he] at h1
  simp at h1

end TuraevViro.Surfaces.IsCutThrough

end
