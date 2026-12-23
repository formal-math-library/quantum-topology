/-
Tests for the cellular cochains of degree one on gluings of polyhedra.
-/
import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.Lemmas.Links3.PolyhedralGluing.IntersectionNumber
import Canon.Published3.PolyhedralGluing.Cochain
import Canon.Published3.PolyhedralGluing.Triangulation
import Canon.Published3.PolyhedralGluing.Vertex.Sanity
import Canon.Published3.Triangulation.Cochains

/-!
# Tests for the cellular cohomology in degree one

* The intersection numbers with a transversely oriented surface are a cocycle.
* The cocycles of the lens space `L(n, 1)` with values in `A` are the elements of `A` which `n`
  kills. The function that is one along the equator of `L(n, k)` is a coboundary for `k = 0` only.
* For a triangulation the cocycles and the coboundaries are those of `edgeCocycles` and
  `vertexCoboundary`.
-/

namespace Published3.CochainSanity

open PolyhedralGluing

open CombinatorialMap (tetrahedron)

variable {D : Type*} [Finite D] {G : PolyhedralGluing D}

/-- The intersection numbers with a transversely oriented surface are a cocycle. -/
theorem signedCount_mem_oneCocycles {S : G.Surface} (o : S.Coorientation) :
    o.signedCount ∈ G.oneCocycles ℤ := by
  refine ⟨o.signedCount_flip, fun d => o.signedCount_glue, fun d => ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  exact o.sum_signedCount _ d fun e => Set.Finite.mem_toFinset _

/-- The sides of the upper and of the lower face of a lens space. -/
theorem setOf_sameCycle_lens (n : ℕ) [NeZero n] (k : ZMod n) (d : ZMod n × Bool) :
    {e | (lens n k).next.SameCycle d e} = Set.range fun i => (i, d.2) := by
  have hpow (i : ZMod n) (b : Bool) (m : ℕ) :
      ((lens n k).next ^ m) (i, b) = (cond b (i + m) (i - m), b) := by
    induction m with
    | zero => cases b <;> simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ]
      cases b
      · exact Prod.ext (sub_sub _ _ _) rfl
      · exact Prod.ext (add_assoc _ _ _) rfl
  ext e
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    exact ⟨_, (hpow _ _ _).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, _ | _⟩ := d
    · refine ⟨(i - j).val, ?_⟩
      rw [zpow_natCast, hpow, ZMod.natCast_zmod_val]
      exact Prod.ext (sub_sub_cancel i j) rfl
    · refine ⟨(j - i).val, ?_⟩
      rw [zpow_natCast, hpow, ZMod.natCast_zmod_val]
      exact Prod.ext (add_sub_cancel i j) rfl

/-- The cocycles of the lens space `L(n, 1)`. -/
theorem mem_oneCocycles_lens (n : ℕ) [NeZero n] (A : Type*) [AddCommGroup A]
    (φ : ZMod n × Bool → A) : φ ∈ (lens n 1).oneCocycles A ↔
      ∃ c : A, n • c = 0 ∧ φ = fun d => cond d.2 c (-c) := by
  have hsum (c : A) (d : ZMod n × Bool) :
      ∑ᶠ e ∈ {e | (lens n 1).next.SameCycle d e}, cond e.2 c (-c) = n • cond d.2 c (-c) := by
    rw [setOf_sameCycle_lens, finsum_mem_range fun i j h => congrArg Prod.fst h,
      finsum_eq_sum_of_fintype]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card]
  constructor
  · intro hφ
    have h (i : ZMod n) : φ (i + 1, true) = φ (i, true) :=
      neg_injective ((hφ.1 (i + 1, true)).symm.trans (hφ.2.1 (i, true) (by simp [lens])))
    have h1 (m : ℕ) : φ ((m : ZMod n), true) = φ (0, true) := by
      induction m with
      | zero => rw [Nat.cast_zero]
      | succ m ih => rw [Nat.cast_succ, h, ih]
    have h2 : φ = fun d => cond d.2 (φ (0, true)) (-φ (0, true)) := by
      funext ⟨i, b⟩
      have h3 : φ (i, true) = φ (0, true) := by rw [← h1 i.val, ZMod.natCast_zmod_val]
      cases b
      · exact (hφ.1 (i, true)).trans (congrArg _ h3)
      · exact h3
    refine ⟨φ (0, true), ?_, h2⟩
    have h3 := hφ.2.2 (0, true)
    rw [h2] at h3
    exact (hsum _ _).symm.trans h3
  · rintro ⟨c, hc, rfl⟩
    refine ⟨?_, ?_, fun d => (hsum c d).trans ?_⟩
    · rintro ⟨i, _ | _⟩
      · exact (neg_neg c).symm
      · rfl
    · rintro ⟨i, _ | _⟩ -
      · exact (neg_neg c).symm
      · rfl
    · obtain ⟨i, _ | _⟩ := d
      · exact (smul_neg n c).trans (by rw [hc, neg_zero])
      · exact hc

/-- Coboundaries are cocycles. -/
theorem coboundary_mem_oneCocycles (A : Type*) [AddCommGroup A] (f : G.Vertex → A) :
    G.coboundary A f ∈ G.oneCocycles A := by
  refine ⟨fun d => ?_, fun d hd => ?_, fun d => ?_⟩
  · have h : G.vertexOf (G.flip d) = G.vertexOf (G.next d) := by
      rw [← PolyhedralGluing.vertexOf_next_flip G (G.flip d), G.flip_flip]
    refine (congrArg₂ (· - ·) (congrArg f (PolyhedralGluing.vertexOf_next_flip G d))
      (congrArg f h)).trans (neg_sub _ _).symm
  · have h : G.vertexOf (G.glue d) = G.vertexOf (G.next d) := by
      rw [← PolyhedralGluing.vertexOf_next_glue G (d := G.glue d), G.glue_glue]
      rw [G.glue_glue]
      exact hd.symm
    refine (congrArg₂ (· - ·) (congrArg f (PolyhedralGluing.vertexOf_next_glue G hd))
      (congrArg f h)).trans (neg_sub _ _).symm
  · refine (finsum_mem_sub_distrib _ _ (Set.toFinite _)).trans (sub_eq_zero.2 ?_)
    refine finsum_mem_eq_of_bijOn G.next ⟨fun e he => ?_, G.next.injective.injOn, fun e he => ?_⟩
      fun _ _ => rfl
    · exact Equiv.Perm.sameCycle_apply_right.2 he
    · exact ⟨G.next.symm e, Equiv.Perm.sameCycle_symm_apply_right.2 he, G.next.apply_symm_apply e⟩

/-- The function that is one along the equator of the lens space `L(n, k)` is a coboundary for
`k = 0` only, when the lens space is a sphere. -/
theorem mem_range_coboundary_lens (n : ℕ) [NeZero n] (k : ZMod n) :
    (fun d : ZMod n × Bool => cond d.2 (1 : ZMod n) (-1)) ∈
      ((lens n k).coboundary (ZMod n)).range ↔ k = 0 := by
  have hk (i : ZMod n) : (lens n k).vertexOf (i + k, true) = (lens n k).vertexOf (i, true) := by
    have h1 := PolyhedralGluing.vertexOf_next_flip (lens n k) (i + k, true)
    have h2 := PolyhedralGluing.vertexOf_next_glue (lens n k) (d := (i, true))
      (by simp [lens])
    exact h1.symm.trans h2
  constructor
  · rintro ⟨f, hf⟩
    have h1 (i : ZMod n) : f ((lens n k).vertexOf (i + 1, true)) =
        f ((lens n k).vertexOf (i, true)) + 1 :=
      sub_eq_iff_eq_add'.1 (congrFun hf (i, true))
    have h2 (m : ℕ) : f ((lens n k).vertexOf ((m : ZMod n), true)) =
        f ((lens n k).vertexOf (0, true)) + m := by
      induction m with
      | zero => rw [Nat.cast_zero, add_zero]
      | succ m ih => rw [Nat.cast_succ, h1, ih, add_assoc]
    have h3 : (lens n k).vertexOf (k, true) = (lens n k).vertexOf (0, true) :=
      (congrArg (fun i => (lens n k).vertexOf (i, true)) (zero_add k)).symm.trans (hk 0)
    have h4 := h2 k.val
    rw [ZMod.natCast_zmod_val, h3] at h4
    exact left_eq_add.1 h4
  · rintro rfl
    have h : ∃ f : (lens n 0).Vertex → ZMod n,
        f ∘ (lens n 0).vertexOf = fun d => cond d.2 d.1 (d.1 + 1) := by
      refine (PolyhedralGluing.Sanity.exists_comp_vertexOf_iff _ _).2 ⟨?_, ?_⟩
      · rintro ⟨i, _ | _⟩ <;> simp [lens]
      · rintro ⟨i, _ | _⟩ - <;> simp [lens]
    obtain ⟨f, hf⟩ := h
    refine ⟨f, funext fun d => (congrArg₂ (· - ·) (congrFun hf _) (congrFun hf d)).trans ?_⟩
    obtain ⟨i, _ | _⟩ := d <;> simp [lens]

/-! ### Triangulations -/

section Triangulation

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} (hg : IsOrientedGluing g.toPartialGluing)
  {A : Type} [AddCommGroup A]

/-- The sum over the sides of a face of a tetrahedron. -/
theorem finsum_mem_face (φ : Fin n × (⊤ : SimpleGraph (Fin 4)).Dart → A) (t : Fin n)
    (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    ∑ᶠ e ∈ {e | (ofTriangulation hg).next.SameCycle (t, d) e}, φ e =
      φ (t, d) + (φ (t, tetrahedron.dual.rot d) +
        φ (t, tetrahedron.dual.rot (tetrahedron.dual.rot d))) := by
  have h3 : (ofTriangulation hg).next ^ 3 = 1 := by
    refine Equiv.ext fun x => Prod.ext rfl ?_
    have h : ∀ d, tetrahedron.dual.rot (tetrahedron.dual.rot (tetrahedron.dual.rot d)) = d := by
      decide +kernel
    exact h x.2
  have hs : {e | (ofTriangulation hg).next.SameCycle (t, d) e} =
      ↑({(t, d), (t, tetrahedron.dual.rot d),
        (t, tetrahedron.dual.rot (tetrahedron.dual.rot d))} : Finset _) := by
    ext e
    rw [Set.mem_ofPred_eq, SameCycle.sameCycle_iff_of_pow_three h3]
    simp only [Finset.coe_insert, Finset.coe_singleton]
    rfl
  have hne : ∀ d, d ≠ tetrahedron.dual.rot d ∧
      d ≠ tetrahedron.dual.rot (tetrahedron.dual.rot d) := by
    decide +kernel
  rw [hs, finsum_mem_coe_finset, Finset.sum_insert, Finset.sum_pair]
  · exact fun h => (hne _).1 (congrArg Prod.snd h)
  · rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact (hne _).1 (congrArg Prod.snd h)
    · exact (hne _).2 (congrArg Prod.snd h)

/-- The side to which a side of a tetrahedron is glued. -/
theorem glue_ofTriangulation (t : Fin n) (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (ofTriangulation hg).glue (t, d) = ((g.partner (t, tetrahedron.face d)).1,
      glueSide (g.vertexMap (t, tetrahedron.face d)) d) :=
  rfl

/-- All faces are glued. -/
theorem glue_ne (t : Fin n) (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (ofTriangulation hg).glue (t, d) ≠ (t, d) := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x => tetrahedron.face x.2) h
  rw [glue_ofTriangulation] at h1 h2
  exact g.partner_ne (t, tetrahedron.face d) (Prod.ext h1 ((g.vertexMap_self _).symm.trans
    ((face_glueSide (g.vertexMap (t, tetrahedron.face d)) (hg _ _ _ rfl) d).symm.trans h2)))

/-- Comparison. The cocycles of a triangulation that is taken as a gluing of polyhedra. -/
theorem mem_oneCocycles_ofTriangulation (φ : Fin n × (⊤ : SimpleGraph (Fin 4)).Dart → A) :
    φ ∈ (ofTriangulation hg).oneCocycles A ↔
      ∃ z ∈ edgeCocycles ℤ A g, φ = fun x => z x.1 x.2.fst x.2.snd := by
  have hface : ∀ d, d.fst ≠ tetrahedron.face d ∧ d.snd ≠ tetrahedron.face d := by decide +kernel
  constructor
  · intro hφ
    let z (t : Fin n) (a b : Fin 4) : A := if h : a ≠ b then φ (t, ⟨(a, b), h⟩) else 0
    have hz (t) {a b} (h : a ≠ b) : z t a b = φ (t, ⟨(a, b), h⟩) := dif_pos h
    have hz0 (t a) : z t a a = 0 := dif_neg fun h => h rfl
    have hneg (t) {a b : Fin 4} (h : a ≠ b) :
        φ (t, ⟨(b, a), h.symm⟩) = -φ (t, ⟨(a, b), h⟩) := hφ.1 (t, ⟨(a, b), h⟩)
    refine ⟨z, ⟨fun t a b c => ?_, fun f a b ha hb => ?_⟩, funext fun x => ?_⟩
    · obtain rfl | hab := eq_or_ne a b
      · rw [hz0, zero_add]
      obtain rfl | hbc := eq_or_ne b c
      · rw [hz0, add_zero]
      obtain rfl | hac := eq_or_ne a c
      · rw [hz0, hz t hab, hz t hbc, hneg t hab, add_neg_cancel]
      have h : ∀ (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
          (tetrahedron.dual.rot ⟨(a, b), hab⟩ = ⟨(b, c), hbc⟩ ∧
            tetrahedron.dual.rot ⟨(b, c), hbc⟩ = ⟨(c, a), hac.symm⟩) ∨
          (tetrahedron.dual.rot ⟨(b, a), hab.symm⟩ = ⟨(a, c), hac⟩ ∧
            tetrahedron.dual.rot ⟨(a, c), hac⟩ = ⟨(c, b), hbc.symm⟩) := by
        decide +kernel
      rw [hz t hab, hz t hbc, hz t hac]
      obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := h a b c hab hbc hac
      · have h3 := (finsum_mem_face hg φ t ⟨(a, b), hab⟩).symm.trans (hφ.2.2 _)
        rw [h1, h2, hneg t hac, ← add_assoc] at h3
        exact add_neg_eq_zero.1 h3
      · have h3 := (finsum_mem_face hg φ t ⟨(b, a), hab.symm⟩).symm.trans (hφ.2.2 _)
        rw [h1, h2, hneg t hab, hneg t hbc] at h3
        exact eq_add_neg_iff_add_eq.1 (neg_add_eq_zero.1 h3)
    · obtain rfl | hab := eq_or_ne a b
      · exact (hz0 _ _).trans (hz0 _ _).symm
      have hab' : g.vertexMap f a ≠ g.vertexMap f b := (g.vertexMap f).injective.ne hab
      have h : ∀ (a b c : Fin 4) (hab : a ≠ b), a ≠ c → b ≠ c →
          c = tetrahedron.face ⟨(a, b), hab⟩ ∨ c = tetrahedron.face ⟨(b, a), hab.symm⟩ := by
        decide +kernel
      rw [hz _ hab, hz _ hab']
      obtain ⟨t, c⟩ := f
      obtain rfl | rfl := h a b c hab ha hb
      · exact (hneg _ hab'.symm).trans (neg_eq_iff_eq_neg.2 (hφ.2.1 _ (glue_ne hg t ⟨(a, b), hab⟩)))
      · refine (hφ.2.1 _ (glue_ne hg t ⟨(b, a), hab.symm⟩)).trans ?_
        rw [hneg t hab, neg_neg]
    · exact (hz x.1 x.2.fst_ne_snd).symm
  · rintro ⟨z, hz, rfl⟩
    have h0 (t a) : z t a a = 0 := by simpa using hz.1 t a a a
    have hneg (t a b) : z t b a = -z t a b :=
      eq_neg_of_add_eq_zero_right ((hz.1 t a b a).trans (h0 t a))
    refine ⟨fun x => hneg _ _ _, fun x _ => ?_, fun x => (finsum_mem_face hg _ _ _).trans ?_⟩
    · refine (hz.2 (x.1, tetrahedron.face x.2) x.2.snd x.2.fst (hface _).2 (hface _).1).trans ?_
      exact hneg _ _ _
    · have hrot : ∀ d, (tetrahedron.dual.rot d).fst = d.snd ∧
          (tetrahedron.dual.rot (tetrahedron.dual.rot d)).snd = d.fst ∧
          (tetrahedron.dual.rot (tetrahedron.dual.rot d)).fst = (tetrahedron.dual.rot d).snd := by
        decide +kernel
      obtain ⟨h1, h2, h3⟩ := hrot x.2
      change z x.1 _ _ + (z x.1 _ _ + z x.1 _ _) = 0
      rw [h1, h2, h3, hz.1, hz.1, h0]

/-- Comparison. The coboundaries of a triangulation that is taken as a gluing of polyhedra. -/
theorem exists_coboundary_ofTriangulation (c : vertexCochains ℤ A g) :
    ∃ f : (ofTriangulation hg).Vertex → A,
      (∀ t d, f ((ofTriangulation hg).vertexOf (t, d)) = c.1 t d.fst) ∧
        (ofTriangulation hg).coboundary A f =
          fun x => (vertexCoboundary ℤ A g c).1 x.1 x.2.fst x.2.snd := by
  have hrot : ∀ d, (tetrahedron.dual.rot d).fst = d.snd := by decide +kernel
  have hface : ∀ d, d.fst ≠ tetrahedron.face d := by decide +kernel
  obtain ⟨f, hf⟩ := (PolyhedralGluing.Sanity.exists_comp_vertexOf_iff (ofTriangulation hg)
    fun x => c.1 x.1 x.2.fst).2 ⟨fun x => congrArg (c.1 x.1) (hrot _), fun x _ =>
      (congrArg (c.1 _) (hrot _)).trans (c.2 (x.1, tetrahedron.face x.2) _ (hface x.2))⟩
  refine ⟨f, fun t d => congrFun hf (t, d), funext fun x => ?_⟩
  exact congrArg₂ (· - ·) ((congrFun hf ((ofTriangulation hg).next x)).trans
    (congrArg (c.1 x.1) (hrot x.2))) (congrFun hf x)

end Triangulation

end Published3.CochainSanity
