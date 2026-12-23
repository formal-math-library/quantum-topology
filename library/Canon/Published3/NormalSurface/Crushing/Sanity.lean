import Canon.Lemmas.Links3.NormalSurface.Crushing
import Canon.NormalSurface.Gluing.Sanity
import Canon.Published3.NormalSurface.Crushing

/-!
# Tests of crushing

* In the doubled tetrahedron the double of a square is a non-trivial normal sphere, the link of a
  vertex is a normal sphere but a trivial one; no non-trivial normal sphere links a vertex.
* The polarization gives the type of the squares.
* Crushing along no squares changes nothing. When one tetrahedron is crushed, the faces of the
  others are glued by the compositions of three maps that the source gives. A triangulation by
  finitely many tetrahedra can be crushed along every polarization, in one way.
* Faces of tetrahedra that remain stay glued, and an oriented triangulation stays oriented. Crushing
  the tetrahedra in two steps gives the same as crushing them at once.
* When one half of the doubled tetrahedron is crushed, the faces of the other half are glued in
  pairs by rotations about their common edges.
-/

namespace Published3

open Equiv NormalSurface TetrahedralGluing Set Canon.Models.DoubledTetrahedron

variable {τ : Type*}

/-! ### Non-trivial normal spheres -/

/-- Example. The double of a square is a non-trivial normal sphere in the doubled tetrahedron. -/
theorem isNontrivialNormalSphere_doubleSquare :
    IsNontrivialNormalSphere doubleGluing (doubleSet GluingSanity.middleSquare) :=
  ⟨GluingSanity.isNormalSurface_square, GluingSanity.square_sphere, 0, 0, GluingSanity.middleSquare,
    ∅, GluingSanity.isDiscSeparating_middleSquare,
    ⟨∅, finite_empty, pairwiseDisjoint_empty, fun _ h => h.elim, sUnion_empty⟩, disjoint_empty _, by
      rw [union_empty]
      rfl⟩

/-- Property. A non-trivial normal sphere is not the link of a vertex. -/
theorem IsNontrivialNormalSphere.not_isVertexLink {g : TetrahedralGluing τ} {S : Set g.space}
    (h : IsNontrivialNormalSphere g S) (v : g.space) : ¬ g.IsVertexLink v S := by
  rintro ⟨-, hS⟩
  obtain ⟨-, -, t, k, D, A, hD, -, -, hDA⟩ := h
  obtain ⟨E, hE, hE0, hdisj, hpart⟩ := hS t
  have hk : IsPieceOfType ((k.natAdd 4).castLE (by norm_num)) D := by
    fin_cases k <;> exact hD
  obtain ⟨⟨x, hx⟩, -, hconn⟩ := isPieceOfType_topology hk
  have hsub : D ⊆ ⋃ a, E a := by
    rw [← hpart, hDA]
    exact subset_union_left
  have hcl : ∀ a, IsClosed (E a) := fun a => by
    by_cases ha : g.vertex t a = v
    · have h1 := hE a ha
      rw [← isPieceOfType_corner] at h1
      exact (isPieceOfType_topology h1).2.1
    · rw [hE0 a ha]
      exact isClosed_empty
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hsub hx)
  have hDc : D ⊆ E c := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn (E c)
      (⋃ a ∈ ({c}ᶜ : Set (Fin 4)), E a) (hcl c)
      (Finite.isClosed_biUnion (toFinite _) fun a _ => hcl a) (fun y hy => by
        obtain ⟨a, ha⟩ := mem_iUnion.1 (hsub hy)
        by_cases hac : a = c
        · exact Or.inl (hac ▸ ha)
        · exact Or.inr (mem_biUnion (show a ∈ ({c}ᶜ : Set (Fin 4)) from hac) ha))
      (by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy.2.2
        exact (hdisj (show a ≠ c from ha)).ne_of_mem hya hy.2.1 rfl) with h | h
    · exact h
    · obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (h hx)
      exact absurd rfl ((hdisj (show a ≠ c from ha)).ne_of_mem hya hc)
  have hv : g.vertex t c = v := by
    by_contra hv
    rw [hE0 c hv] at hc
    exact hc
  have key : ∀ a b : Fin 4, a ≠ b →
      (a ∈ ({0, k.succ} : Finset (Fin 4)) ↔ b ∉ ({0, k.succ} : Finset _)) →
        c = a ∨ c = b := fun a b hab h => by
    have h1 := ((hE c hv).inter_edgeOf_nonempty_iff hab).1
      (((hD.inter_edgeOf_nonempty_iff hab).2 h).mono (inter_subset_inter_left _ hDc))
    simp only [Finset.mem_singleton] at h1
    tauto
  clear * - key
  revert c k
  decide

/-- Non-example. The link of a vertex of the doubled tetrahedron is a normal sphere, but not a
non-trivial one. -/
theorem not_isNontrivialNormalSphere_doubleLink :
    doubleGluing.IsNormalSurface (doubleLink 0 2) ∧
      Nonempty (doubleLink 0 2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ IsNontrivialNormalSphere doubleGluing (doubleLink 0 2) :=
  ⟨GluingSanity.isNormalSurface_link, GluingSanity.link_sphere, fun h =>
    h.not_isVertexLink _ GluingSanity.isVertexLink_link⟩

/-! ### Polarizations -/

/-- Value. The polarization gives the type of the squares, if only one type occurs. -/
theorem polarization_eq_some {q : τ → Fin 3 → ℕ} {t : τ} {k : Fin 3} (hk : q t k ≠ 0)
    (h : ∀ l, q t l ≠ 0 → l = k) : polarization q t = some k := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2
    ⟨k, List.mem_finRange k, decide_eq_true hk⟩ :
      ((List.finRange 3).find? fun k => q t k ≠ 0).isSome)
  have h1 := List.find?_some hl
  rw [← h l (of_decide_eq_true h1)]
  exact hl

/-- Value. Exactly the tetrahedra without squares remain. -/
theorem mem_uncrushed_polarization_iff {q : τ → Fin 3 → ℕ} {t : τ} :
    t ∈ uncrushed (polarization q) ↔ ∀ k, q t k = 0 := by
  simp [uncrushed, polarization, List.find?_eq_none]

/-! ### Crushing -/

/-- Value. The faces of a crushed tetrahedron are identified by the permutation `(0 a)(b c)`, when
its squares separate the vertices `0` and `a` from `b` and `c`. -/
theorem crushedFace_eq : ∀ (k : Fin 3) (b c : Fin 4), b ≠ 0 → b ≠ k.succ → c ≠ 0 → c ≠ k.succ →
    b ≠ c → crushedFace k = swap 0 k.succ * swap b c := by
  decide

/-- Value. Crushing along no squares changes nothing. -/
theorem isCrushing_none_iff (g : TetrahedralGluing τ)
    (g' : TetrahedralGluing (uncrushed fun _ : τ => none)) :
    IsCrushing g (fun _ => none) g' ↔ ∀ (t : uncrushed fun _ : τ => none) (a : Fin 4),
      g.partner (t, a) = (((g'.partner (t, a)).1 : τ), (g'.partner (t, a)).2) ∧
        g.vertexMap (t, a) = g'.vertexMap (t, a) := by
  refine forall₂_congr fun t a => ⟨fun h => ?_, fun h => ?_⟩
  · rcases Relation.ReflTransGen.cases_head h with h | ⟨y, ⟨k, hk, -⟩, -⟩
    · exact Prod.ext_iff.1 h
    · exact absurd hk (by simp)
  · rw [h.1, h.2]

/-- Value. Let one tetrahedron `i` be crushed along its squares of the type `k`, and let none of its
faces be glued to another one of them. The face that was glued to its face `s` is then glued to the
one that was glued to its face `crushedFace k s`, by the composition of the three maps of the
source. -/
theorem IsCrushing.partner_eq {g : TetrahedralGluing τ} {p : τ → Option (Fin 3)}
    {g' : TetrahedralGluing (uncrushed p)} (h : IsCrushing g p g') {i : τ} {k : Fin 3}
    (hi : p i = some k) (hp : ∀ t, t ≠ i → p t = none) (hg : ∀ s, (g.partner (i, s)).1 ≠ i)
    (s : Fin 4) :
    let f (s : Fin 4) : uncrushed p × Fin 4 :=
      (⟨(g.partner (i, s)).1, hp _ (hg s)⟩, (g.partner (i, s)).2)
    g'.partner (f s) = f (crushedFace k s) ∧ g'.vertexMap (f s) =
      g.vertexMap (i, crushedFace k s) * swap s (crushedFace k s) * (g.vertexMap (i, s))⁻¹ := by
  intro f
  have h0 : g.partner ((f s).1, (f s).2) = (i, s) := g.partner_partner (i, s)
  have h1 : g.vertexMap ((f s).1, (f s).2) = (g.vertexMap (i, s))⁻¹ := g.vertexMap_partner (i, s)
  have h2 := h (f s).1 (f s).2
  rw [h0, h1] at h2
  have h3 := CrushStep.eq_of_reaches h2 (.single ⟨k, hi, rfl⟩) (g'.partner (f s)).1.2
    (hp _ (hg (crushedFace k s)))
  have h4 := Prod.ext_iff.1 (Prod.ext_iff.1 h3).1
  exact ⟨Prod.ext (Subtype.ext h4.1) h4.2, (Prod.ext_iff.1 h3).2⟩

/-- Example. When the second half of the doubled tetrahedron is crushed, two faces of the first half
are glued by the exchange of the vertices opposite to them, and so are the other two. -/
theorem IsCrushing.partner_doubleGluing {k : Fin 3} {p : Fin 2 → Option (Fin 3)} (h0 : p 0 = none)
    (h1 : p 1 = some k) {g' : TetrahedralGluing (uncrushed p)} (h : IsCrushing doubleGluing p g')
    (s : Fin 4) : g'.partner (⟨0, h0⟩, s) = (⟨0, h0⟩, crushedFace k s) ∧
      g'.vertexMap (⟨0, h0⟩, s) = swap s (crushedFace k s) := by
  have h2 := h.partner_eq h1 (fun t ht => by
    obtain rfl : t = 0 := by omega
    exact h0) (fun s => by revert s; decide) s
  exact ⟨h2.1, h2.2.trans (by
    change 1 * swap s (crushedFace k s) * 1⁻¹ = _
    rw [one_mul, inv_one, mul_one])⟩

/-- Property. Two faces that are glued to each other stay glued in the same way when none of their
two tetrahedra is crushed. -/
theorem IsCrushing.partner_of_uncrushed {g : TetrahedralGluing τ} {p : τ → Option (Fin 3)}
    {g' : TetrahedralGluing (uncrushed p)} (h : IsCrushing g p g') {t u : uncrushed p} {a b : Fin 4}
    (hab : g.partner (t, a) = ((u : τ), b)) :
    g'.partner (t, a) = (u, b) ∧ g'.vertexMap (t, a) = g.vertexMap (t, a) := by
  have h1 := CrushStep.eq_of_reaches (h t a) .refl (g'.partner (t, a)).1.2 (by rw [hab]; exact u.2)
  rw [hab] at h1
  have h2 := Prod.ext_iff.1 (Prod.ext_iff.1 h1).1
  exact ⟨Prod.ext (Subtype.ext h2.1) h2.2, (Prod.ext_iff.1 h1).2⟩

/-- Property. If all faces are glued by orientation reversing maps, as in an oriented triangulation,
then the same holds after crushing. -/
theorem IsCrushing.sign_vertexMap {g : TetrahedralGluing τ} {p : τ → Option (Fin 3)}
    {g' : TetrahedralGluing (uncrushed p)} (h : IsCrushing g p g')
    (hg : ∀ f, Perm.sign (g.vertexMap f) = -1) (f : uncrushed p × Fin 4) :
    Perm.sign (g'.vertexMap f) = -1 := by
  have hne : ∀ k a, a ≠ crushedFace k a := by decide
  have key : ∀ {x y}, Relation.ReflTransGen (CrushStep g p) x y → Perm.sign x.2 = -1 →
      Perm.sign y.2 = -1 := by
    intro x y hxy hx
    induction hxy with
    | refl => exact hx
    | tail _ hyz ih =>
      obtain ⟨k, -, rfl⟩ := hyz
      simp [hg, Perm.sign_swap (hne k _), ih]
  exact key (h f.1 f.2) (hg _)

/-- Property. Let a triangulation be crushed along the squares in some of its tetrahedra, and the
result along those in some of the others. This gives the same as crushing all at once. So the
tetrahedra may be crushed one after the other, as in the source. -/
theorem IsCrushing.isIso_of_steps {g : TetrahedralGluing τ} {p : τ → Option (Fin 3)}
    {g₁ : TetrahedralGluing (uncrushed p)} (h₁ : IsCrushing g p g₁)
    {q : uncrushed p → Option (Fin 3)} {g₂ : TetrahedralGluing (uncrushed q)}
    (h₂ : IsCrushing g₁ q g₂) {r : τ → Option (Fin 3)} {g₃ : TetrahedralGluing (uncrushed r)}
    (h₃ : IsCrushing g r g₃) (hp : ∀ t, p t ≠ none → r t = p t)
    (hq : ∀ t : uncrushed p, r t = q t) : g₂.IsIso g₃ := by
  -- a way through tetrahedra that are crushed first is a way through crushed tetrahedra
  have hway : ∀ {x y : (τ × Fin 4) × Perm (Fin 4)} (σ : Perm (Fin 4)),
      Relation.ReflTransGen (CrushStep g p) x y →
        Relation.ReflTransGen (CrushStep g r) (x.1, x.2 * σ) (y.1, y.2 * σ) := fun σ h => by
    refine h.lift (fun x => (x.1, x.2 * σ)) ?_
    rintro a b ⟨k, hk, rfl⟩
    exact ⟨k, by rw [hp _ (by simp [hk]), hk], by simp only [mul_assoc]⟩
  -- and so is a way in the triangulation that arises from them
  have hlift : ∀ {x y : (uncrushed p × Fin 4) × Perm (Fin 4)},
      Relation.ReflTransGen (CrushStep g₁ q) x y →
        Relation.ReflTransGen (CrushStep g r) (((x.1.1 : τ), x.1.2), x.2)
          (((y.1.1 : τ), y.1.2), y.2) := fun h => by
    induction h with
    | refl => exact .refl
    | @tail z _ _ hz ih =>
      obtain ⟨k, hk, rfl⟩ := hz
      refine ih.trans (.head ⟨k, (hq _).trans hk, rfl⟩ ?_)
      simpa only [mul_assoc] using
        hway (swap z.1.2 (crushedFace k z.1.2) * z.2) (h₁ z.1.1 (crushedFace k z.1.2))
  let e : uncrushed q ≃ uncrushed r :=
    { toFun := fun t => ⟨t.1.1, (hq t.1).trans t.2⟩
      invFun := fun t => ⟨⟨t.1, by
        by_contra h
        exact h ((hp _ h).symm.trans t.2)⟩, (hq _).symm.trans t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e, fun _ => 1, fun f => ?_⟩
  have h := (hway 1 (h₁ f.1 f.2)).trans (by simpa only [mul_one] using hlift (h₂ f.1 f.2))
  rw [mul_one] at h
  have h' := CrushStep.eq_of_reaches (h₃ (e f.1) f.2) h (g₃.partner (e f.1, f.2)).1.2
    (e (g₂.partner f).1).2
  have h4 := Prod.ext_iff.1 (Prod.ext_iff.1 h').1
  exact ⟨Prod.ext (Subtype.ext h4.1) h4.2, by simpa using (Prod.ext_iff.1 h').2⟩

/-- Property. A triangulation by finitely many tetrahedra can be crushed along every polarization,
and the result is unique. -/
theorem existsUnique_isCrushing [Finite τ] (g : TetrahedralGluing τ) (p : τ → Option (Fin 3)) :
    ∃! g', IsCrushing g p g' :=
  ⟨_, isCrushing_crush g p, fun _ h => h.eq (isCrushing_crush g p)⟩

end Published3
