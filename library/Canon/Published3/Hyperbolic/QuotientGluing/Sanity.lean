import Canon.Published3.Hyperbolic.QuotientGluing
import Canon.Published3.Hyperbolic.CuspidalMaps.Sanity
import Canon.Published3.Triangulation.OrbitGluing
import Canon.Topology.Triangulation.OrderedGluing.Sanity

/-!
# Tests of the triangulation of a quotient

* the space of the induced gluing is the orbit space of the triangulated space;
* for hyperbolic space with the parabolic fixed points of a group of orientation-preserving
  isometries it is the cusp compactification;
* the quotient of a regular covering of a gluing is that gluing; in particular the tessellation of
  hyperbolic space that belongs to the figure-eight knot complement gives back its two tetrahedra;
* the quotient is also the one that `OrbitGluing` describes, by representatives of the orbits;
* the torus `ℝ³/ℤ³` is glued from the six tetrahedra of a cube, with a computed value.
-/

namespace Published3.QuotientGluingSanity

open InvariantTriangulation

universe u v

variable {Γ : Type u} [Group Γ] (T : InvariantTriangulation.{u, v} Γ)

/-! ### The triangulated space -/

/-- Two points of tetrahedra are the same point of a common triangle. -/
def GlueStep (a b : Σ _ : T.Tet, stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ i : Fin 4, a.2.1 i = 0 ∧ b.1 = (T.partner (a.1, i)).1 ∧
    ∀ j : Fin 3, b.2.1 ((T.partner (a.1, i)).2.succAbove j) = a.2.1 (i.succAbove j)

/-- The space that the tetrahedra triangulate. -/
def Space : Type v :=
  Quot (GlueStep T)

instance : TopologicalSpace (Space T) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The group acts on the triangulated space. -/
instance : MulAction Γ (Space T) where
  smul γ := Quot.map (fun a => ⟨γ • a.1, a.2⟩) (by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨i, hi, h1, h2⟩
    have h := T.partner_smul γ (t, i)
    simp only at h1 h2 h
    exact ⟨i, hi, by simp only [h, h1], by simpa only [h] using h2⟩)
  one_smul := by
    rintro ⟨t, x⟩
    exact congrArg (Quot.mk _) (by simp)
  mul_smul γ δ := by
    rintro ⟨t, x⟩
    exact congrArg (Quot.mk _) (by simp [mul_smul])

/-- The triangles of the induced gluing are paired as the triangles of representatives. -/
theorem partner_quotientGluing {n : ℕ} (e : T.Orbits ≃ Fin n) (t : T.Tet) (i : Fin 4) :
    (T.quotientGluing e).partner (e (Quotient.mk _ t), i) =
      (e (Quotient.mk _ (T.partner (t, i)).1), (T.partner (t, i)).2) := by
  change Prod.map e id (T.quotientPartner (e.symm (e _), i)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Property. The induced gluing triangulates the quotient: its space is the orbit space of the
triangulated space, the orbit of a point of a tetrahedron being the point with the same coordinates
in the tetrahedron of the orbit. -/
theorem exists_homeomorph_orbitSpace {n : ℕ} (e : T.Orbits ≃ Fin n) :
    ∃ f : MulAction.orbitRel.Quotient Γ (Space T) ≃ₜ (T.quotientGluing e).Space,
      ∀ t x, f (Quotient.mk _ (Quot.mk _ ⟨t, x⟩)) =
        (T.quotientGluing e).toSpace (e (Quotient.mk _ t)) x := by
  set K := T.quotientGluing e with hK
  let F : Space T → K.Space := Quot.lift (fun a => K.toSpace (e (Quotient.mk _ a.1)) a.2) (by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨i, hi, h1, h2⟩
    have h := partner_quotientGluing T e t i
    simp only at h1 h2
    subst h1
    exact Quot.sound ⟨i, hi, (congrArg Prod.fst h).symm, fun j => by rw [← h2 j, h]⟩)
  have hF : Continuous F := continuous_quot_lift _ (continuous_sigma fun t =>
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id :
      Continuous fun x : stdSimplex ℝ (Fin 4) => ((e (Quotient.mk _ t) : Fin K.numTet), x)))
  let F' : MulAction.orbitRel.Quotient Γ (Space T) → K.Space := Quotient.lift F (by
    rintro _ ⟨t, x⟩ ⟨γ, rfl⟩
    exact congrArg (fun k => K.toSpace (e k) x) (Quotient.sound ⟨γ, rfl⟩))
  let G₀ : Fin K.numTet × stdSimplex ℝ (Fin 4) → MulAction.orbitRel.Quotient Γ (Space T) :=
    fun a => Quotient.lift (fun t => Quotient.mk _ (Quot.mk _ ⟨t, a.2⟩)) (by
      rintro _ t ⟨γ, rfl⟩
      exact Quotient.sound ⟨γ, rfl⟩) (e.symm a.1)
  have hG₀ (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) :
      G₀ (e (Quotient.mk _ t), x) = Quotient.mk _ (Quot.mk _ ⟨t, x⟩) := by
    simp only [G₀, Equiv.symm_apply_apply]
    rfl
  let G : K.Space → MulAction.orbitRel.Quotient Γ (Space T) := Quot.lift G₀ (by
    rintro ⟨k, x⟩ ⟨k', y⟩ ⟨i, hi, h1, h2⟩
    obtain ⟨⟨t⟩, rfl⟩ := e.surjective k
    have h := partner_quotientGluing T e t i
    simp only at h1 h2
    obtain rfl := h1.trans (congrArg Prod.fst h)
    have h' : (K.partner (e (Quotient.mk _ t), i)).2 = (T.partner (t, i)).2 :=
      congrArg (fun b => b.2) h
    refine (hG₀ _ _).trans (Eq.trans ?_ (hG₀ _ _).symm)
    exact congrArg (Quotient.mk _) (Quot.sound ⟨i, hi, rfl, fun j => h' ▸ h2 j⟩))
  have hG : Continuous G := by
    refine continuous_quot_lift _ (continuous_prod_of_discrete_left.2 fun k => ?_)
    obtain ⟨⟨t⟩, rfl⟩ := e.surjective k
    have h : Continuous fun x : stdSimplex ℝ (Fin 4) => (Quotient.mk _ (Quot.mk _ ⟨t, x⟩) :
        MulAction.orbitRel.Quotient Γ (Space T)) :=
      continuous_quot_mk.comp (continuous_quot_mk.comp continuous_sigmaMk)
    exact h.congr fun x => (hG₀ t x).symm
  refine ⟨⟨⟨F', G, ?_, ?_⟩, hF.quotient_lift _, hG⟩, fun _ _ => rfl⟩
  · rintro ⟨t, x⟩
    exact hG₀ t x
  · rintro ⟨k, x⟩
    obtain ⟨⟨t⟩, rfl⟩ := e.surjective k
    exact congrArg F' (hG₀ t x)

open Hyperbolic in
/-- Property. The case of hyperbolic manifolds. Let `Γ` be a group of orientation-preserving
isometries of hyperbolic space whose cusp compactification is Hausdorff, and let the triangulated
space be mapped continuously, bijectively and equivariantly to hyperbolic space with the parabolic
fixed points of `Γ`. Then the induced gluing triangulates the cusp compactification. -/
theorem exists_homeomorph_cuspCompactification
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hΓ : Γ ≤ orientationPreserving)
    [T2Space (CuspCompactification Γ)] (T : InvariantTriangulation.{0, v} Γ)
    {φ : Space T → CuspidalHalfSpace Γ} (hφ : Continuous φ) (hb : Function.Bijective φ)
    (he : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (hg : moebius g ∈ Γ) (z : Space T),
      φ ((⟨moebius g, hg⟩ : Γ) • z) = cuspidalMap g (CuspidalMapsSanity.conj_mem hg) (φ z))
    {n : ℕ} (e : T.Orbits ≃ Fin n) :
    ∃ f : (T.quotientGluing e).Space ≃ₜ CuspCompactification Γ, ∀ t x,
      f ((T.quotientGluing e).toSpace (e (Quotient.mk _ t)) x) =
        CuspCompactification.mk (φ (Quot.mk _ ⟨t, x⟩)) := by
  obtain ⟨f, hf⟩ := exists_homeomorph_orbitSpace T e
  have : CompactSpace (T.quotientGluing e).Space :=
    inferInstanceAs (CompactSpace (Quot _))
  have : CompactSpace (MulAction.orbitRel.Quotient Γ (Space T)) := f.symm.compactSpace
  let F : MulAction.orbitRel.Quotient Γ (Space T) → CuspCompactification Γ :=
    Quotient.lift (fun z => CuspCompactification.mk (φ z)) (by
      rintro _ z ⟨⟨γ, hγ⟩, rfl⟩
      obtain ⟨g, rfl⟩ := hΓ hγ
      exact ((CuspidalMapsSanity.mk_eq_mk_iff hΓ _ _).2 ⟨g, hγ, (he g hγ z).symm⟩).symm)
  have hF : Continuous F := by
    have h : Continuous fun z => CuspCompactification.mk (φ z) := continuous_quot_mk.comp hφ
    exact h.quotient_lift _
  have hF' : Function.Bijective F := by
    constructor
    · rintro ⟨z⟩ ⟨w⟩ h
      obtain ⟨g, hg, h⟩ := (CuspidalMapsSanity.mk_eq_mk_iff hΓ _ _).1 h
      have h' : (⟨moebius g, hg⟩ : Γ) • z = w := hb.1 ((he g hg z).trans h)
      exact (Quotient.sound (s := MulAction.orbitRel Γ (Space T)) ⟨_, h'⟩).symm
    · rintro ⟨y⟩
      obtain ⟨z, rfl⟩ := hb.2 y
      exact ⟨Quotient.mk _ z, rfl⟩
  refine ⟨f.symm.trans (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF') hF),
    fun t x => ?_⟩
  rw [← hf]
  exact congrArg F (f.symm_apply_apply _)

/-! ### Regular coverings -/

/-- The triangulation of a regular covering of a glued space with group `Γ`: one copy of the
tetrahedra for each element of the group, the copies of `γ` and `γ * g a` meeting along the triangle
`a`. -/
def covering (K : OrderedGluing) (ε : Fin K.numTet → ℤˣ)
    (hε : ∀ a : Fin K.numTet × Fin 4,
      ε (K.partner a).1 * (-1) ^ ((K.partner a).2 : ℕ) = -(ε a.1 * (-1) ^ (a.2 : ℕ)))
    (g : Fin K.numTet × Fin 4 → Γ) (hg : ∀ a, g (K.partner a) = (g a)⁻¹) :
    InvariantTriangulation Γ where
  Tet := Γ × Fin K.numTet
  mulAction :=
    { smul := fun γ t => (γ * t.1, t.2)
      one_smul := fun t => Prod.ext (one_mul t.1) rfl
      mul_smul := fun γ δ t => Prod.ext (mul_assoc γ δ t.1) rfl }
  partner a := ((a.1.1 * g (a.1.2, a.2), (K.partner (a.1.2, a.2)).1), (K.partner (a.1.2, a.2)).2)
  partner_partner a := by
    simp only [Prod.mk.eta, K.partner_partner, hg, mul_inv_cancel_right]
  partner_smul γ a := Prod.ext (Prod.ext (mul_assoc γ a.1.1 _) rfl) rfl
  sign t := ε t.2
  sign_partner a := hε (a.1.2, a.2)
  sign_smul _ _ := rfl

/-- The orbits of the copies of the tetrahedra. -/
def coveringOrbits (K : OrderedGluing) (ε : Fin K.numTet → ℤˣ)
    (hε : ∀ a : Fin K.numTet × Fin 4,
      ε (K.partner a).1 * (-1) ^ ((K.partner a).2 : ℕ) = -(ε a.1 * (-1) ^ (a.2 : ℕ)))
    (g : Fin K.numTet × Fin 4 → Γ) (hg : ∀ a, g (K.partner a) = (g a)⁻¹) :
    (covering K ε hε g hg).Orbits ≃ Fin K.numTet where
  toFun := Quotient.lift Prod.snd (by rintro _ t ⟨γ, rfl⟩; rfl)
  invFun k := Quotient.mk _ ((1, k) : Γ × Fin K.numTet)
  left_inv := by
    rintro ⟨γ, k⟩
    exact Quotient.sound ⟨γ⁻¹, Prod.ext (inv_mul_cancel γ) rfl⟩
  right_inv _ := rfl

/-- Property. The induced gluing of the quotient of a regular covering is the gluing that was
covered. -/
theorem exists_quotientGluing_covering (K : OrderedGluing) (ε : Fin K.numTet → ℤˣ)
    (hε : ∀ a : Fin K.numTet × Fin 4,
      ε (K.partner a).1 * (-1) ^ ((K.partner a).2 : ℕ) = -(ε a.1 * (-1) ^ (a.2 : ℕ)))
    (g : Fin K.numTet × Fin 4 → Γ) (hg : ∀ a, g (K.partner a) = (g a)⁻¹) :
    ∃ e : (covering K ε hε g hg).Orbits ≃ Fin K.numTet,
      (covering K ε hε g hg).quotientGluing e = K :=
  ⟨coveringOrbits K ε hε g hg, rfl⟩

/-- Example. Hyperbolic space is tessellated by the images of two regular ideal tetrahedra under the
group of the figure-eight knot complement, which is generated by the isometries `g` that pair their
faces. For this group and these elements, or any others, the induced gluing of the quotient is that
of the figure-eight knot complement from two tetrahedra. -/
theorem exists_quotientGluing_figureEight (g : Fin 2 × Fin 4 → Γ)
    (hg : ∀ a, g (OrderedGluingSanity.figureEight.partner a) = (g a)⁻¹) :
    ∃ e : _ ≃ Fin 2,
      (covering OrderedGluingSanity.figureEight ![1, -1] (by decide) g hg).quotientGluing e =
        OrderedGluingSanity.figureEight :=
  exists_quotientGluing_covering OrderedGluingSanity.figureEight ![1, -1] (by decide) g hg

/-- Example. Every group acts freely on the tetrahedra of an invariant triangulation. -/
theorem exists_free (Γ : Type) [Group Γ] :
    ∃ T : InvariantTriangulation.{0, 0} Γ, Nonempty T.Tet ∧
      ∀ (γ : Γ) (t : T.Tet), γ • t = t → γ = 1 :=
  ⟨covering OrderedGluingSanity.figureEight ![1, -1] (by decide) 1 (fun _ => inv_one.symm),
    ⟨((1, 0) : Γ × Fin 2)⟩, fun γ t h => mul_eq_right.1 (congrArg (fun s : Γ × Fin 2 => s.1) h)⟩

/-- Link. Gluing data for the quotient of a set `𝒯` of tetrahedra, with vertices numbered so that
the orders agree on common faces, are those of an invariant triangulation with these tetrahedra, and
the induced gluing pairs the faces in the same way. -/
theorem exists_partner_quotientGluing_eq {V : Type*} [MulAction Γ V] {𝒯 : Set (Set V)} {n : ℕ}
    (D : OrbitGluing Γ 𝒯 (Fin n)) (hD : D.IsOrdered) :
    ∃ (T : InvariantTriangulation.{u, u} Γ) (f : T.Tet ≃ 𝒯) (e : T.Orbits ≃ Fin n),
      (∀ (γ : Γ) (t : T.Tet), (f (γ • t) : Set V) = (fun v => γ • v) '' (f t : Set V)) ∧
        ∀ a, (T.quotientGluing e).partner a = D.partner a := by
  have key : ∀ (σ : Equiv.Perm (Fin 4)) (i : Fin 4),
      (∀ a b, a ≠ i → b ≠ i → a < b → σ a < σ b) → Equiv.Perm.sign σ = -1 →
        (-1 : ℤˣ) ^ (σ i : ℕ) = -(-1) ^ (i : ℕ) := by
    decide
  have hε (a : Fin n × Fin 4) : (1 : Fin n → ℤˣ) (D.partner a).1 * (-1) ^ ((D.partner a).2 : ℕ) =
      -((1 : Fin n → ℤˣ) a.1 * (-1) ^ (a.2 : ℕ)) := by
    have h := key (D.vertexMap a) a.2 (hD a) (D.sign_vertexMap a)
    rw [D.vertexMap_self] at h
    simpa using h
  let K : OrderedGluing := ⟨n, D.partner, D.partner_partner, D.partner_ne, 1, hε⟩
  let f : Γ × Fin n ≃ 𝒯 := Equiv.ofBijective
    (fun p => ⟨Set.range fun a => p.1 • D.vertex p.2 a, D.range_mem p.1 p.2⟩)
    ⟨fun p q h => (D.existsUnique_range_eq _ (D.range_mem q.1 q.2)).unique (congrArg Subtype.val h)
      rfl, fun t => (D.existsUnique_range_eq t.1 t.2).exists.imp fun _ => Subtype.ext⟩
  refine ⟨covering K 1 hε D.element D.element_partner, f, coveringOrbits K 1 hε _ _, ?_,
    fun _ => rfl⟩
  rintro γ ⟨δ, i⟩
  change Set.range (fun a => (γ * δ) • D.vertex i a) = _ '' Set.range (fun a => δ • D.vertex i a)
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun a => mul_smul γ δ _)

/-! ### The three-dimensional torus -/

/-- The triangulation of `ℝ³` in which every unit cube with integral corners is cut into six
tetrahedra. The tetrahedron `(v, σ)` has the vertices `v`, `v + e_{σ 0}`, `v + e_{σ 0} + e_{σ 1}`
and `v + (1, 1, 1)` in this order; the integral translations act. -/
def cubes : InvariantTriangulation (Multiplicative (Fin 3 → ℤ)) where
  Tet := (Fin 3 → ℤ) × Equiv.Perm (Fin 3)
  mulAction :=
    { smul := fun w t => (w.toAdd + t.1, t.2)
      one_smul := fun t => Prod.ext (zero_add t.1) rfl
      mul_smul := fun w w' t => Prod.ext (add_assoc w.toAdd w'.toAdd t.1) rfl }
  partner a := match a.2 with
    | 0 => ((a.1.1 + Pi.single (a.1.2 0) 1, a.1.2 * finRotate 3), 3)
    | 1 => ((a.1.1, a.1.2 * Equiv.swap 0 1), 1)
    | 2 => ((a.1.1, a.1.2 * Equiv.swap 1 2), 2)
    | 3 => ((a.1.1 - Pi.single (a.1.2 2) 1, a.1.2 * (finRotate 3)⁻¹), 0)
  partner_partner := by
    have h0 : finRotate 3 2 = 0 := by decide
    have h2 : (-1 : Fin 3) = 2 := rfl
    rintro ⟨⟨v, σ⟩, i⟩
    fin_cases i
    · exact Prod.ext (Prod.ext (by simp [h0]) (mul_inv_cancel_right _ _)) rfl
    · exact Prod.ext (Prod.ext rfl (Equiv.mul_swap_mul_self _ _ _)) rfl
    · exact Prod.ext (Prod.ext rfl (Equiv.mul_swap_mul_self _ _ _)) rfl
    · exact Prod.ext (Prod.ext (by simp [h2]) (inv_mul_cancel_right _ _)) rfl
  partner_smul := by
    rintro w ⟨⟨v, σ⟩, i⟩
    fin_cases i
    · exact Prod.ext (Prod.ext (add_assoc w.toAdd v _) rfl) rfl
    · rfl
    · rfl
    · exact Prod.ext (Prod.ext (add_sub_assoc w.toAdd v _) rfl) rfl
  sign t := Equiv.Perm.sign t.2
  sign_partner := by
    have h : Equiv.Perm.sign (finRotate 3) = 1 := by decide
    have h' : (-1 : ℤˣ) ^ 3 = -1 := by decide
    rintro ⟨⟨v, σ⟩, i⟩
    fin_cases i <;> simp [h, h']
  sign_smul _ _ := rfl

/-- Each tetrahedron of the triangulation of `ℝ³` is a translate of exactly one at the origin. -/
def cubesOrbits : cubes.Orbits ≃ Equiv.Perm (Fin 3) where
  toFun := Quotient.lift Prod.snd (by rintro _ t ⟨w, rfl⟩; rfl)
  invFun σ := Quotient.mk _ ((0, σ) : (Fin 3 → ℤ) × Equiv.Perm (Fin 3))
  left_inv := by
    rintro ⟨v, σ⟩
    exact Quotient.sound ⟨Multiplicative.ofAdd (-v), Prod.ext (neg_add_cancel v) rfl⟩
  right_inv _ := rfl

/-- Value. The torus `ℝ³/ℤ³` is triangulated by six tetrahedra. -/
theorem nonempty_cubesOrbits_equiv : Nonempty (cubes.Orbits ≃ Fin 6) :=
  ⟨cubesOrbits.trans (Fintype.equivFinOfCardEq (by decide))⟩

/-- Value. In the torus the triangle opposite to the first vertex of the tetrahedron of the
permutation `1` is glued to the triangle opposite to the last vertex of the one of the cyclic
permutation `i ↦ i + 1`. -/
theorem partner_quotientGluing_cubes (e : Equiv.Perm (Fin 3) ≃ Fin 6) :
    (cubes.quotientGluing (cubesOrbits.trans e)).partner (e 1, 0) = (e (finRotate 3), 3) :=
  (partner_quotientGluing cubes (cubesOrbits.trans e)
    ((0, 1) : (Fin 3 → ℤ) × Equiv.Perm (Fin 3)) 0).trans
    (congrArg (fun σ => (e σ, (3 : Fin 4))) (one_mul (finRotate 3)))

end Published3.QuotientGluingSanity
