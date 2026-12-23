/-
Tests of spheres that meet a knot in meridian discs.
-/
import Canon.Lemmas.Links3.Manifold3.LevelSphere
import Canon.Published3.Manifold3.MeridionalSphere

/-!
# Spheres that meet a knot in meridian discs, tested

Such a sphere is homeomorphic to `S²`, crosses the knot in as many points as there are discs, and
contains with a point of the solid torus the whole meridian disc through it. A great sphere across a
great circle of the 3-sphere has two discs; no such sphere contains the knot.
-/

namespace Published3.MeridionalSphereSanity

open Metric Set Topology
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {n : ℕ} {S : Set M}

/-- It is a sphere. -/
theorem nonempty_homeomorph_sphere (h : IsMeridionalSphere T n S) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨⟨c, hc, rfl⟩, -⟩ := h
  let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    fun u => (u, 0)
  have hf : IsEmbedding f :=
    .of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst (by fun_prop)
  have hr : c '' {x | x.2 = 0} = range (c ∘ f) := by
    rw [range_comp]
    congr 1
    ext ⟨u, t⟩
    exact ⟨fun h => ⟨u, Prod.ext rfl h.symm⟩, fun ⟨v, h⟩ => h ▸ rfl⟩
  rw [hr]
  exact ⟨(hc.isEmbedding.comp hf).toHomeomorph.symm⟩

/-- With a point of the solid torus the sphere contains the meridian disc through it. -/
theorem apply_mem (h : IsMeridionalSphere T n S) {t : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (ht : T 0 (t, w) ∈ S) : T 0 (t, w') ∈ S := by
  obtain ⟨-, Z, -, hS⟩ := h
  have h1 : T 0 (t, w) ∈ S ∩ T.closedTube :=
    ⟨ht, mem_iUnion.2 ⟨0, _, ⟨trivial, by simpa using hw⟩, rfl⟩⟩
  rw [hS] at h1
  obtain ⟨⟨s, v⟩, ⟨hs, -⟩, h⟩ := h1
  obtain ⟨-, -, k, hk⟩ := T.injective h
  have he : Circle.exp t = Circle.exp s := Circle.exp_eq_exp.2 ⟨-k, by push_cast; linarith⟩
  exact (hS.ge ⟨(t, w'), ⟨by rwa [he], hw'⟩, rfl⟩).1

/-- The points of the knot, numbered by the circle. -/
theorem injective_core (T : Knot.Tube K) :
    Function.Injective fun z : Circle => T 0 (z.1.arg, 0) := by
  intro z z' h
  obtain ⟨-, -, k, hk⟩ := T.injective h
  rw [← Circle.exp_arg z, ← Circle.exp_arg z']
  exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩

/-- The sphere crosses the knot in `n` points. -/
theorem encard_inter_carrier (h : IsMeridionalSphere T n S) : (S ∩ K.carrier).encard = n := by
  obtain ⟨-, Z, rfl, hS⟩ := h
  have hZ : S ∩ K.carrier = (fun z : Circle => T 0 (z.1.arg, 0)) '' Z := by
    ext x
    constructor
    · rintro ⟨hx, hK⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hK
      obtain rfl := Subsingleton.elim i 0
      rw [← T.core] at hx
      obtain ⟨⟨s, v⟩, ⟨hs, -⟩, h⟩ := hS.le ⟨hx, mem_iUnion.2 ⟨0, _, ⟨trivial, by simp⟩, rfl⟩⟩
      obtain rfl : v = 0 := T.disc_eq_of_apply_eq h
      refine ⟨Circle.exp s, hs, ?_⟩
      rw [← T.core, ← h]
      exact T.apply_arg_exp 0 s 0
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(hS.ge ⟨_, ⟨by simpa using hz, by simp⟩, rfl⟩).1,
        mem_iUnion.2 ⟨0, _, (T.core _ _).symm⟩⟩
  rw [hZ, (injective_core T).encard_image, encard_coe_eq_coe_finsetCard]

/-- The knot does not lie on the sphere. -/
theorem not_carrier_subset (h : IsMeridionalSphere T n S) : ¬ K.carrier ⊆ S := by
  intro hK
  have hn := encard_inter_carrier h
  rw [inter_eq_right.2 hK] at hn
  have : Infinite Circle :=
    Circle.argEquiv.infinite_iff.2 (Ioc.infinite (neg_lt_self Real.pi_pos))
  refine infinite_range_of_injective (injective_core T) ((finite_of_encard_eq_coe hn).subset ?_)
  rintro _ ⟨z, rfl⟩
  exact mem_iUnion.2 ⟨0, _, (T.core _ _).symm⟩

/-- A great sphere across the great circle meets it in two discs. -/
theorem isMeridionalSphere_great : IsMeridionalSphere (Knot.SphereTube.tube 0) 2
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | y.1 1 = 0} := by
  classical
  refine ⟨LevelSphere.exists_collar_great, {1, -1}, Finset.card_pair fun h => ?_, ?_⟩
  · have := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at this
  · ext x
    constructor
    · rintro ⟨hx, hxT⟩
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxT
      obtain rfl := Subsingleton.elim i 0
      exact ⟨(t, w), ⟨by simpa using (LevelSphere.tube_apply_one_eq_zero_iff t w).1 hx,
        by simpa using hw⟩, rfl⟩
    · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
      exact ⟨(LevelSphere.tube_apply_one_eq_zero_iff t w).2 (by simpa using ht),
        mem_iUnion.2 ⟨0, _, ⟨trivial, by simpa using hw⟩, rfl⟩⟩

end Published3.MeridionalSphereSanity
