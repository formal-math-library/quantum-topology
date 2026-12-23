import Canon.Published3.Triangulation.Coboundary
import Canon.Published3.Triangulation.Cochains
import Canon.Published2.FacePairing.Sanity
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for the cochains of a triangulation

* The cocycles are described by the conditions of the source: opposite orientations have opposite
  values and the three values around a face add up to zero.
* The coboundary of a function vanishes exactly if the function is constant on every tetrahedron.
* The lens space `L(4, 1)`, triangulated by one tetrahedron: the 1-cocycles are the elements `x` of
  the coefficients with `4 x = 0` and all coboundaries vanish, so this is the first cohomology.
* On an H-triangulation the cocycles are its colourings, and the coboundary is the change of a
  colouring by a function on the vertices.
-/

namespace Published3.CochainsSanity

open Published2.FacePairing Published2.FacePairingSanity TuraevViro

section General

variable {R A : Type*} [Ring R] [AddCommGroup A] [Module R A] {τ : Type*} {g : TetrahedralGluing τ}

/-- The conditions of the source for a cocycle. -/
theorem mem_edgeCocycles_iff {z : τ → Fin 4 → Fin 4 → A} : z ∈ edgeCocycles R A g ↔
    (∀ t a b, z t b a = -z t a b) ∧ (∀ t a, z t a a = 0) ∧
      (∀ t a b c, a ≠ b → b ≠ c → c ≠ a → z t a b + z t b c + z t c a = 0) ∧
        ∀ (f : τ × Fin 4) (a b : Fin 4), a ≠ f.2 → b ≠ f.2 →
          z (g.partner f).1 (g.vertexMap f a) (g.vertexMap f b) = z f.1 a b := by
  constructor
  · rintro ⟨h, hg⟩
    have h₀ : ∀ t a, z t a a = 0 := fun t a => by simpa using h t a a a
    refine ⟨fun t a b => eq_neg_of_add_eq_zero_right (by rw [h, h₀]), h₀,
      fun t a b c _ _ _ => ?_, hg⟩
    rw [h, h, h₀]
  · rintro ⟨hn, h₀, h, hg⟩
    refine ⟨fun t a b c => ?_, hg⟩
    by_cases hab : a = b
    · rw [hab, h₀, zero_add]
    by_cases hbc : b = c
    · rw [← hbc, h₀, add_zero]
    by_cases hca : c = a
    · rw [hca, hn, neg_add_cancel, h₀]
    · rw [eq_neg_of_add_eq_zero_left (h t a b c hab hbc hca), ← hn]

/-- The coboundary of a function on the vertices vanishes exactly if the function is constant on
each tetrahedron. -/
theorem vertexCoboundary_eq_zero_iff {c : vertexCochains R A g} :
    vertexCoboundary R A g c = 0 ↔ ∀ t a b, c.1 t a = c.1 t b := by
  refine ⟨fun h t a b => (sub_eq_zero.1 (congrFun₃ (congrArg Subtype.val h) t a b)).symm,
    fun h => ?_⟩
  exact Subtype.ext (funext₃ fun t a b => sub_eq_zero.2 (h t b a))

/-- The value at the end of an edge is the value at its start plus the coboundary. -/
theorem add_vertexCoboundary : ∀ {R A : Type*} [Ring R] [AddCommGroup A] [Module R A] {τ : Type*}
    {g : TetrahedralGluing τ} (c : vertexCochains R A g) (t : τ) (a b : Fin 4),
    c.1 t a + (vertexCoboundary R A g c).1 t a b = c.1 t b :=
  fun _ _ _ _ => add_sub_cancel _ _

end General

/-! ### The lens space `L(4, 1)` -/

/-- The **lens space** `L(4, 1)`, triangulated by one tetrahedron with vertices `0, 1, 2, 3`: the
cyclic shift of the vertices glues the face `012` to the face `123` and the face `023` to the face
`130`. -/
def lensGluing : TetrahedralGluing Unit where
  partner f := ((), Fin.rev f.2)
  vertexMap f := if f.2 = 3 ∨ f.2 = 1 then finRotate 4 else (finRotate 4)⁻¹
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

variable (R A : Type*) [Ring R] [AddCommGroup A] [Module R A]

/-- **The first cohomology of the lens space**: a 1-cocycle is determined by its value `x` on the
edge from `0` to `1`, and the values that occur are those with `4 x = 0`. -/
theorem bijOn_edgeCocycles_lensGluing :
    Set.BijOn (fun z => z () 0 1) (edgeCocycles R A lensGluing : Set (Unit → Fin 4 → Fin 4 → A))
      {x | (4 : ℤ) • x = 0} := by
  have key : ∀ z ∈ edgeCocycles R A lensGluing, (4 : ℤ) • z () 0 1 = 0 ∧
      ∀ a b : Fin 4, z () a b = ((b : ℕ) - (a : ℕ) : ℤ) • z () 0 1 := fun z hz => by
    have h₁ : z () 1 2 = z () 0 1 := hz.2 ((), 3) 0 1 (by decide) (by decide)
    have h₂ : z () 2 3 = z () 1 2 := hz.2 ((), 3) 1 2 (by decide) (by decide)
    have h₃ : z () 3 0 = z () 2 3 := hz.2 ((), 1) 2 3 (by decide) (by decide)
    have h₀₀ : z () 0 0 = 0 := by simpa using hz.1 () 0 0 0
    have h₀₂ := hz.1 () 0 1 2
    have h₀₃ := hz.1 () 0 2 3
    have h₀ : ∀ a : Fin 4, z () 0 a = ((a : ℕ) : ℤ) • z () 0 1 := fun a => by
      fin_cases a
      · simpa using h₀₀
      · simp
      · change z () 0 2 = (2 : ℤ) • z () 0 1
        linear_combination (norm := module) h₁ - h₀₂
      · change z () 0 3 = (3 : ℤ) • z () 0 1
        linear_combination (norm := module) h₂ + (2 : ℤ) • h₁ - h₀₂ - h₀₃
    refine ⟨?_, fun a b => ?_⟩
    · linear_combination (norm := module)
        hz.1 () 0 3 0 + h₀₀ + h₀₃ + h₀₂ - h₃ - (2 : ℤ) • h₂ - (3 : ℤ) • h₁
    rw [← sub_eq_iff_eq_add'.2 (hz.1 () 0 a b).symm, h₀ a, h₀ b]
    module
  refine ⟨fun z hz => (key z hz).1, fun z hz w hw h => ?_, fun x hx => ?_⟩
  · funext _ a b
    rw [(key z hz).2, (key w hw).2, show z () 0 1 = w () 0 1 from h]
  · refine ⟨fun _ a b => ((b : ℕ) - (a : ℕ) : ℤ) • x, ⟨fun _ a b c => ?_, fun f a b _ _ => ?_⟩,
      by simp⟩
    · module
    · obtain ⟨n, hn⟩ := (show ∀ (f : Unit × Fin 4) (a b : Fin 4), (4 : ℤ) ∣
        ((lensGluing.vertexMap f b : ℕ) - (lensGluing.vertexMap f a : ℕ)) - ((b : ℕ) - (a : ℕ)) by
          decide) f a b
      rw [← sub_eq_zero, ← sub_smul, hn, mul_comm, mul_smul]
      exact (congrArg (n • ·) hx).trans (smul_zero n)

/-- All vertices of the lens space are one, so all coboundaries are zero. -/
theorem vertexCoboundary_lensGluing : vertexCoboundary R A lensGluing = 0 := by
  refine LinearMap.ext fun c => vertexCoboundary_eq_zero_iff.2 fun _ a b => ?_
  have h : ∀ a : Fin 4, c.1 () a = c.1 () 0 := fun a => by
    have h₁ : c.1 () 1 = c.1 () 0 := c.2 ((), 3) 0 (by decide)
    have h₂ : c.1 () 2 = c.1 () 1 := c.2 ((), 3) 1 (by decide)
    have h₃ : c.1 () 3 = c.1 () 2 := c.2 ((), 3) 2 (by decide)
    fin_cases a
    exacts [rfl, h₁, h₂.trans h₁, h₃.trans (h₂.trans h₁)]
  rw [h a, h b]

/-- Modulo three every 1-cocycle of the lens space is zero, but not modulo two. -/
theorem edgeCocycles_zmod : edgeCocycles ℤ (ZMod 3) lensGluing = ⊥ ∧
    edgeCocycles ℤ (ZMod 2) lensGluing ≠ ⊥ := by
  refine ⟨(Submodule.eq_bot_iff _).2 fun z hz => ?_, fun h => ?_⟩
  · have hb := bijOn_edgeCocycles_lensGluing ℤ (ZMod 3)
    refine hb.injOn hz (zero_mem _) ((show ∀ x : ZMod 3, (4 : ℤ) • x = 0 → x = 0 by decide) _ ?_)
    exact hb.mapsTo hz
  · obtain ⟨z, hz, hz₁⟩ := (bijOn_edgeCocycles_lensGluing ℤ (ZMod 2)).surjOn
      (show (4 : ℤ) • (1 : ZMod 2) = 0 by decide)
    rw [SetLike.mem_coe, h, Submodule.mem_bot] at hz
    rw [hz] at hz₁
    exact absurd hz₁ (by decide)

/-! ### The 3-sphere -/

/-- The **3-sphere**, triangulated as the boundary of the 4-simplex with vertices `0, …, 4`: the
vertex `a` of the tetrahedron `t` is the vertex `t + a + 1` of the 4-simplex, modulo five. -/
def sphereGluing : TetrahedralGluing (Fin 5) where
  partner f := (f.1 + f.2.castSucc + 1, Fin.rev f.2)
  vertexMap f := ![(finRotate 4)⁻¹, ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩,
    ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩, finRotate 4] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- **The 0-cochains of the sphere are the functions on its five vertices.** -/
theorem mem_vertexCochains_sphereGluing : ∀ (R A : Type*) [Ring R] [AddCommGroup A] [Module R A]
    (c : Fin 5 → Fin 4 → A), c ∈ vertexCochains R A sphereGluing ↔
      ∃ φ : Fin 5 → A, ∀ t a, c t a = φ (t + a.castSucc + 1) := by
  intro R A _ _ _ c
  refine ⟨fun hc => ⟨fun v => c (v + 4) 0, fun t a => ?_⟩, ?_⟩
  · change c t a = c (t + a.castSucc + 1 + 4) 0
    rw [add_assoc _ 1 4, show (1 + 4 : Fin 5) = 0 from rfl, add_zero]
    refine Fin.cases ?_ (fun i => ?_) a
    · exact congrArg (c · 0) (add_zero t).symm
    · obtain ⟨h₁, h₂⟩ := (show ∀ (t : Fin 5) (i : Fin 3),
        (sphereGluing.partner (t, i.castSucc)).1 = t + i.succ.castSucc ∧
          sphereGluing.vertexMap (t, i.castSucc) i.succ = 0 by decide) t i
      rw [← h₁, ← h₂]
      exact (hc (t, i.castSucc) i.succ i.castSucc_lt_succ.ne').symm
  · rintro ⟨φ, hφ⟩ f a ha
    rw [hφ, hφ]
    exact congrArg φ ((show ∀ (f : Fin 5 × Fin 4) (a : Fin 4), a ≠ f.2 →
      (sphereGluing.partner f).1 + (sphereGluing.vertexMap f a).castSucc + 1 =
        f.1 + a.castSucc + 1 by decide) f a ha)

/-! ### Colourings of H-triangulations -/

section Colouring

variable {R A} {M : Type*} [TopologicalSpace M]

/-- A function on the edges of the tetrahedra agrees on the two sides of each face exactly if it
agrees on each side and its partner. -/
theorem forall_side_iff {T : GluedTetrahedra M} {X : Type*} {z : T.Tet → Fin 4 → Fin 4 → X} :
    (∀ (s : T.Tet × Fin 4) (a b : Fin 4), a ≠ s.2 → b ≠ s.2 →
      z ((facePairing T).partner s).1 ((facePairing T).vertexMap s a)
        ((facePairing T).vertexMap s b) = z s.1 a b) ↔
      ∀ f a b, a ≠ (T.side (f, false)).2 → b ≠ (T.side (f, false)).2 →
        z (T.side (f, true)).1 (T.perm f a) (T.perm f b) = z (T.side (f, false)).1 a b := by
  refine ⟨fun h f a b ha hb => ?_, fun h s a b ha hb => ?_⟩
  · have := h _ a b ha hb
    rwa [partner_side, (facePairing_side T f).2] at this
  · obtain ⟨⟨f, i⟩, rfl⟩ := T.side.surjective s
    rw [partner_side]
    cases i
    · rw [(facePairing_side T f).2]
      exact h f a b ha hb
    · rw [(facePairing_side_true T f).2]
      have hne : ∀ a, a ≠ (T.side (f, true)).2 → (T.perm f)⁻¹ a ≠ (T.side (f, false)).2 :=
        fun a ha h' => ha (by rw [← T.perm_apex, ← h']; exact ((T.perm f).apply_symm_apply a).symm)
      refine (h f _ _ (hne a ha) (hne b hb)).symm.trans ?_
      exact congrArg₂ (z _) ((T.perm f).apply_symm_apply a) ((T.perm f).apply_symm_apply b)

variable {L : Set M} {H : HTriangulation M L} {K : TetrahedralGluing H.tri.Tet}

/-- **The cocycles of an H-triangulation are its colourings.** -/
theorem mem_edgeCocycles_iff_exists_colouring (hK : K.partner = (facePairing H.tri).partner)
    (hK' : K.vertexMap = (facePairing H.tri).vertexMap) {z : H.tri.Tet → Fin 4 → Fin 4 → A} :
    z ∈ edgeCocycles R A K ↔ ∃ Φ : H.Colouring A, Φ.value = z := by
  refine ⟨fun hz => ⟨⟨z, forall_side_iff.1 fun s a b ha hb => ?_,
    fun t a b c => (hz.1 t a b c).symm⟩, rfl⟩, ?_⟩
  · rw [← hK, ← hK']
    exact hz.2 s a b ha hb
  · rintro ⟨Φ, rfl⟩
    refine ⟨fun t a b c => (Φ.value_add t a b c).symm, ?_⟩
    rw [hK, hK']
    exact forall_side_iff.2 Φ.value_perm

/-- **A colouring changes by the coboundary** when a function on the vertices is used to change it.
-/
theorem exists_addCoboundary_value (hK : K.partner = (facePairing H.tri).partner)
    (hK' : K.vertexMap = (facePairing H.tri).vertexMap) (Φ : H.Colouring A) (c : H.tri.Vertex → A) :
    ∃ c' : vertexCochains R A K, (∀ t a, c'.1 t a = c (HTriangulation.vertex H t a)) ∧
      (HTriangulation.addCoboundary Φ c).value = Φ.value + (vertexCoboundary R A K c').1 := by
  refine ⟨⟨fun t a => c (HTriangulation.vertex H t a), fun s a ha => ?_⟩, fun _ _ => rfl, rfl⟩
  rw [hK, hK']
  exact (forall_side_iff (z := fun t a _ => c (HTriangulation.vertex H t a))).2
    (fun f a _ ha _ => congrArg c (HTriangulation.vertex_perm H f ha)) s a a ha ha

end Colouring

end Published3.CochainsSanity
