/-
Tests for the bistellar moves on gluings of tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.IdealMoves
import Canon.Lemmas.Topology.TetrahedralGluing.Surgery
import Canon.Published2.GluingMoves
import Canon.Published2.GluingPattern.Stellar

/-!
# Tests for the bistellar moves on gluings of tetrahedra

The boundary of the 4-simplex arises by a 1–4 move from two tetrahedra glued along their boundaries.
A 1–4 move can be made at every tetrahedron, adds three tetrahedra and keeps the glued space; the
tetrahedra that it exchanges are those of `GluingPattern.tetrahedron` and
`GluingPattern.coneTetrahedra`.  Being connected under moves is an equivalence, and connected
gluings have homeomorphic spaces.  No 2–3 or 3–2 move can be made on a single tetrahedron.
-/

namespace Published2.GluingMoves.Sanity

open TetrahedralGluing

universe u

/-! ### The patterns that the 1–4 move exchanges -/

section Pattern

variable {τ : Type u} {K : TetrahedralGluing (τ ⊕ Unit)} {L : TetrahedralGluing (τ ⊕ Fin 4)}

/-- The new tetrahedra are glued to each other as in the pattern of the four cones. -/
theorem partner_eq_of_coneTetrahedra (h : IsStarring K L) {k l k' l' : Fin 4}
    (hp : GluingPattern.coneTetrahedra.partner (.inl (k, l)) = .inl (k', l')) :
    L.partner (.inr k, l) = (.inr k', l') ∧
      L.vertexMap (.inr k, l) = GluingPattern.coneTetrahedra.vertexMap (.inl (k, l)) := by
  have hlk : l ≠ k := by
    rintro rfl
    simp [GluingPattern.coneTetrahedra] at hp
  have hp' : GluingPattern.coneTetrahedra.partner (.inl (k, l)) = .inl (l, k) := if_neg hlk
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl_injective (hp.symm.trans hp'))
  rw [(h.1 _ _ hlk.symm).1, (h.1 _ _ hlk.symm).2]
  exact ⟨rfl, (if_neg hlk).symm⟩

/-- The faces of the old tetrahedron become the faces of the new ones that have the same boundary
triangle in the patterns. -/
theorem outerFace_eq_of_partner {b a k l : Fin 4}
    (h : GluingPattern.tetrahedron.partner (.inr b) = .inl ((), a))
    (h' : GluingPattern.coneTetrahedra.partner (.inr b) = .inl (k, l)) :
    outerFace (τ := τ) (.inr (), a) = (.inr k, l) := by
  obtain rfl : b = a := congrArg Prod.snd (Sum.inl_injective h)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl_injective h')
  rfl

end Pattern

/-! ### The 1–4 move keeps the glued space -/

section Starring

variable {τ : Type u} {K : TetrahedralGluing (τ ⊕ Unit)} {L : TetrahedralGluing (τ ⊕ Fin 4)}

/-- The point of the old tetrahedron that is the point `y` of the cone over its face `k` from the
centre. -/
noncomputable def oldPoint (k : Fin 4) (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => (if c = k then 0 else y c) + y k / 4, fun c => by
    have := y.2.1 c
    have := y.2.1 k
    dsimp only
    split_ifs <;> positivity, by
    have h : y 0 + y 1 + y 2 + y 3 = 1 := (Fin.sum_univ_four (y : Fin 4 → ℝ)).symm.trans y.2.2
    rw [Fin.sum_univ_four]
    fin_cases k <;> simp <;> linarith⟩

/-- The point of the cone over the face `k` that is the point `x` of the old tetrahedron, when the
coordinate `k` of `x` is the least one. -/
noncomputable def newPoint (k : Fin 4) (x : stdSimplex ℝ (Fin 4)) (hk : ∀ j, x k ≤ x j) :
    stdSimplex ℝ (Fin 4) :=
  ⟨fun c => if c = k then 4 * x k else x c - x k, fun c => by
    have := x.2.1 k
    dsimp only
    split_ifs
    · positivity
    · exact sub_nonneg.2 (hk c), by
    have h : x 0 + x 1 + x 2 + x 3 = 1 := (Fin.sum_univ_four (x : Fin 4 → ℝ)).symm.trans x.2.2
    rw [Fin.sum_univ_four]
    fin_cases k <;> simp <;> linarith⟩

/-- The coordinates of a point of a cone in the old tetrahedron. -/
theorem oldPoint_apply (k : Fin 4) (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) :
    (oldPoint k y : Fin 4 → ℝ) c = (if c = k then 0 else y c) + y k / 4 :=
  rfl

/-- The coordinates of a point of the old tetrahedron in a cone. -/
theorem newPoint_apply (k : Fin 4) (x : stdSimplex ℝ (Fin 4)) (hk : ∀ j, x k ≤ x j) (c : Fin 4) :
    (newPoint k x hk : Fin 4 → ℝ) c = if c = k then 4 * x k else x c - x k :=
  rfl

/-- A point of the face `k` is itself in the cone over this face. -/
theorem oldPoint_eq_self {k : Fin 4} {y : stdSimplex ℝ (Fin 4)} (hy : y k = 0) :
    oldPoint k y = y := by
  ext c
  rcases eq_or_ne c k with rfl | hc
  · simp [oldPoint_apply, hy]
  · simp [oldPoint_apply, hy, hc]

/-- A point of the face `k` is itself in the cone over this face. -/
theorem newPoint_eq_self {k : Fin 4} {x : stdSimplex ℝ (Fin 4)} (hx : x k = 0) (hk) :
    newPoint k x hk = x := by
  ext c
  rcases eq_or_ne c k with rfl | hc
  · simp [newPoint_apply, hx]
  · simp [newPoint_apply, hx, hc]

/-- Every point has a least coordinate. -/
theorem exists_least (x : stdSimplex ℝ (Fin 4)) : ∃ k, ∀ j, x k ≤ x j :=
  Finite.exists_min fun j => x j

/-- The map from the new tetrahedra to the old space. -/
noncomputable def toOld (K : TetrahedralGluing (τ ⊕ Unit)) :
    (Σ _ : τ ⊕ Fin 4, stdSimplex ℝ (Fin 4)) → K.space
  | ⟨.inl t, y⟩ => Quot.mk _ ⟨.inl t, y⟩
  | ⟨.inr k, y⟩ => Quot.mk _ ⟨.inr (), oldPoint k y⟩

/-- The map from the old tetrahedra to the new space. -/
noncomputable def toNew (L : TetrahedralGluing (τ ⊕ Fin 4)) :
    (Σ _ : τ ⊕ Unit, stdSimplex ℝ (Fin 4)) → L.space
  | ⟨.inl t, x⟩ => Quot.mk _ ⟨.inl t, x⟩
  | ⟨.inr _, x⟩ =>
      Quot.mk _ ⟨.inr (exists_least x).choose, newPoint _ x (exists_least x).choose_spec⟩

/-- The image in the new space does not depend on the least coordinate that is chosen. -/
theorem toNew_eq (h : IsStarring K L) (k : Fin 4) (x : stdSimplex ℝ (Fin 4))
    (hk : ∀ j, x k ≤ x j) : toNew L ⟨.inr (), x⟩ = Quot.mk _ ⟨.inr k, newPoint k x hk⟩ := by
  have key (k l : Fin 4) (hk : ∀ j, x k ≤ x j) (hl : ∀ j, x l ≤ x j) :
      (Quot.mk _ ⟨.inr k, newPoint k x hk⟩ : L.space) = Quot.mk _ ⟨.inr l, newPoint l x hl⟩ := by
    rcases eq_or_ne k l with rfl | hkl
    · rfl
    have he : x k = x l := le_antisymm (hk l) (hl k)
    rw [mk_eq_mk_partner L (.inr k, l) (newPoint k x hk) (by simp [newPoint_apply, hkl.symm, he]),
      (h.1 k l hkl).1, (h.1 k l hkl).2]
    refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) ?_
    ext c
    rcases eq_or_ne c k with rfl | hck
    · simp [newPoint_apply, hkl, hkl.symm, he]
    rcases eq_or_ne c l with rfl | hcl
    · simp [newPoint_apply, he]
    simp [newPoint_apply, hck, hcl, Equiv.swap_apply_of_ne_of_ne, he]
  exact key _ k _ hk

/-- The map to the old space on an outer face. -/
theorem toOld_outerFace (f : (τ ⊕ Unit) × Fin 4) (x : stdSimplex ℝ (Fin 4)) (hx : x f.2 = 0) :
    toOld K ⟨(outerFace f).1, x⟩ = Quot.mk _ ⟨f.1, x⟩ := by
  obtain ⟨t | _, a⟩ := f
  · rfl
  · exact congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (oldPoint_eq_self hx)

/-- The map to the new space on a face. -/
theorem toNew_outerFace (h : IsStarring K L) (f : (τ ⊕ Unit) × Fin 4) (x : stdSimplex ℝ (Fin 4))
    (hx : x f.2 = 0) : toNew L ⟨f.1, x⟩ = Quot.mk _ ⟨(outerFace f).1, x⟩ := by
  obtain ⟨t | _, a⟩ := f
  · rfl
  · have hk (j) : x a ≤ x j := hx.le.trans (x.2.1 j)
    exact (toNew_eq h a x hk).trans
      (congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) (newPoint_eq_self hx hk))

/-- A face before the move and the face that it becomes are opposite to the same label. -/
theorem outerFace_snd (f : (τ ⊕ Unit) × Fin 4) : (outerFace f).2 = f.2 := by
  obtain ⟨t | _, a⟩ := f <;> rfl

/-- A point of a face is glued to a point of the partner face. -/
theorem relabelPoint_partner {σ : Type u} (G : TetrahedralGluing σ) (f : σ × Fin 4)
    {x : stdSimplex ℝ (Fin 4)} (hx : x f.2 = 0) :
    (relabelPoint (G.vertexMap f)⁻¹ x : Fin 4 → ℝ) (G.partner f).2 = 0 := by
  rw [relabelPoint_apply, ← G.vertexMap_self f, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hx]

/-- The map to the old space respects the gluing. -/
theorem toOld_respects (h : IsStarring K L) {p q : Σ _ : τ ⊕ Fin 4, stdSimplex ℝ (Fin 4)}
    (hpq : L.Glued p q) : toOld K p = toOld K q := by
  refine apply_eq_of_glued L (toOld K) (fun f x hx => ?_) hpq
  have outer (g : (τ ⊕ Unit) × Fin 4) (hg : outerFace g = f) :
      toOld K ⟨f.1, x⟩ = toOld K ⟨(L.partner f).1, relabelPoint (L.vertexMap f)⁻¹ x⟩ := by
    subst hg
    rw [outerFace_snd] at hx
    rw [(h.2 g).1, (h.2 g).2, toOld_outerFace g x hx,
      toOld_outerFace _ _ (relabelPoint_partner K g hx), mk_eq_mk_partner K g x hx]
  obtain ⟨t | k, l⟩ := f
  · exact outer (.inl t, l) rfl
  rcases eq_or_ne k l with rfl | hkl
  · exact outer (.inr (), k) rfl
  rw [(h.1 k l hkl).1, (h.1 k l hkl).2]
  refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) ?_
  ext c
  dsimp only at hx
  rcases eq_or_ne c k with rfl | hck
  · simp [oldPoint_apply, hkl, hx]
  rcases eq_or_ne c l with rfl | hcl
  · simp [oldPoint_apply, hkl.symm, hx]
  simp [oldPoint_apply, hck, hcl, Equiv.swap_apply_of_ne_of_ne]

/-- The map to the new space respects the gluing. -/
theorem toNew_respects (h : IsStarring K L) {p q : Σ _ : τ ⊕ Unit, stdSimplex ℝ (Fin 4)}
    (hpq : K.Glued p q) : toNew L p = toNew L q := by
  refine apply_eq_of_glued K (toNew L) (fun f x hx => ?_) hpq
  rw [toNew_outerFace h f x hx, toNew_outerFace h _ _ (relabelPoint_partner K f hx),
    mk_eq_mk_partner L (outerFace f) x (by rw [outerFace_snd, hx]), (h.2 f).1, (h.2 f).2]

/-- The map to the old space is continuous. -/
theorem continuous_toOld : Continuous (toOld K) := by
  refine continuous_sigma ?_
  rintro (t | k)
  · exact continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun _ : τ ⊕ Unit => stdSimplex ℝ (Fin 4)) (i := .inl t))
  have hc (c : Fin 4) : Continuous fun y : stdSimplex ℝ (Fin 4) => y c :=
    (continuous_apply c).comp continuous_subtype_val
  have ho : Continuous (oldPoint k) := by
    refine (continuous_pi fun c => ?_ : Continuous fun (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) =>
      (if c = k then 0 else y c) + y k / 4).subtype_mk _
    split_ifs
    · exact continuous_const.add ((hc k).div_const 4)
    · exact (hc c).add ((hc k).div_const 4)
  exact continuous_quot_mk.comp
    ((continuous_sigmaMk (σ := fun _ : τ ⊕ Unit => stdSimplex ℝ (Fin 4)) (i := .inr ())).comp ho)

/-- The map to the new space is continuous. -/
theorem continuous_toNew (h : IsStarring K L) : Continuous (toNew L) := by
  refine continuous_sigma ?_
  rintro (t | ⟨⟩)
  · exact continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun _ : τ ⊕ Fin 4 => stdSimplex ℝ (Fin 4)) (i := .inl t))
  have hc (c : Fin 4) : Continuous fun y : stdSimplex ℝ (Fin 4) => y c :=
    (continuous_apply c).comp continuous_subtype_val
  let C (k : Fin 4) : Set (stdSimplex ℝ (Fin 4)) := {x | ∀ j, x k ≤ x j}
  have hcl (k) : IsClosed (C k) := by
    simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (hc _) (hc _)
  refine (locallyFinite_of_finite C).continuous
    (Set.iUnion_eq_univ_iff.2 fun x => exists_least x) hcl fun k => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hn : Continuous fun x : C k => newPoint k x.1 x.2 := by
    refine (continuous_pi fun c => ?_ : Continuous fun (x : C k) (c : Fin 4) =>
      if c = k then 4 * x.1 k else x.1 c - x.1 k).subtype_mk _
    have hc' (c : Fin 4) : Continuous fun x : C k => x.1 c := (hc c).comp continuous_subtype_val
    split_ifs
    · exact continuous_const.mul (hc' k)
    · exact (hc' c).sub (hc' k)
  refine (continuous_quot_mk.comp ((continuous_sigmaMk
    (σ := fun _ : τ ⊕ Fin 4 => stdSimplex ℝ (Fin 4)) (i := .inr k)).comp hn)).congr fun x => ?_
  exact (toNew_eq h k x.1 x.2).symm

/-- The 1–4 move does not change the glued space. -/
theorem nonempty_homeomorph_of_isStarring (h : IsStarring K L) :
    Nonempty (K.space ≃ₜ L.space) := by
  let φ : K.space → L.space := Quot.lift (toNew L) fun _ _ => toNew_respects h
  let ψ : L.space → K.space := Quot.lift (toOld K) fun _ _ => toOld_respects h
  refine ⟨⟨⟨φ, ψ, ?_, ?_⟩, continuous_quot_lift _ (continuous_toNew h),
    continuous_quot_lift _ continuous_toOld⟩⟩
  · rintro ⟨⟨t | ⟨⟩, x⟩⟩
    · rfl
    obtain ⟨k, hk⟩ := exists_least x
    change ψ (toNew L ⟨.inr (), x⟩) = _
    rw [toNew_eq h k x hk]
    refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) ?_
    ext c
    rcases eq_or_ne c k with rfl | hck
    · simp [oldPoint_apply, newPoint_apply]
    · simp [oldPoint_apply, newPoint_apply, hck]
  · rintro ⟨⟨t | k, y⟩⟩
    · rfl
    have hk (j : Fin 4) : oldPoint k y k ≤ oldPoint k y j := by
      have : 0 ≤ y j := y.2.1 j
      simp only [oldPoint_apply, if_true]
      split_ifs <;> linarith
    change toNew L ⟨.inr (), oldPoint k y⟩ = _
    rw [toNew_eq h k _ hk]
    refine congrArg (fun z => Quot.mk _ (Sigma.mk _ z)) ?_
    ext c
    rcases eq_or_ne c k with rfl | hck
    · simp [oldPoint_apply, newPoint_apply]
      ring
    · simp [oldPoint_apply, newPoint_apply, hck]

end Starring

/-! ### Every tetrahedron can be subdivided -/

section Exists

variable {τ : Type u} (K : TetrahedralGluing (τ ⊕ Unit))

/-- The partner of a face after the 1–4 move. -/
def starPartner : (τ ⊕ Fin 4) × Fin 4 → (τ ⊕ Fin 4) × Fin 4
  | (.inl t, a) => outerFace (K.partner (.inl t, a))
  | (.inr k, l) => if l = k then outerFace (K.partner (.inr (), k)) else (.inr l, k)

/-- The vertex map of a face after the 1–4 move. -/
def starVertexMap : (τ ⊕ Fin 4) × Fin 4 → Equiv.Perm (Fin 4)
  | (.inl t, a) => K.vertexMap (.inl t, a)
  | (.inr k, l) => if l = k then K.vertexMap (.inr (), k) else Equiv.swap k l

/-- The partner of an old face after the move. -/
theorem starPartner_outerFace (f : (τ ⊕ Unit) × Fin 4) :
    starPartner K (outerFace f) = outerFace (K.partner f) := by
  obtain ⟨t | _, a⟩ := f
  · rfl
  · exact if_pos rfl

/-- The vertex map of an old face after the move. -/
theorem starVertexMap_outerFace (f : (τ ⊕ Unit) × Fin 4) :
    starVertexMap K (outerFace f) = K.vertexMap f := by
  obtain ⟨t | _, a⟩ := f
  · rfl
  · exact if_pos rfl

/-- A face after the 1–4 move is an old face or lies between two new tetrahedra. -/
theorem exists_outerFace_or (f : (τ ⊕ Fin 4) × Fin 4) :
    (∃ g : (τ ⊕ Unit) × Fin 4, outerFace g = f) ∨ ∃ k l : Fin 4, k ≠ l ∧ f = (.inr k, l) := by
  obtain ⟨t | k, l⟩ := f
  · exact .inl ⟨(.inl t, l), rfl⟩
  · rcases eq_or_ne k l with rfl | h
    · exact .inl ⟨(.inr (), k), rfl⟩
    · exact .inr ⟨k, l, h, rfl⟩

/-- Different faces become different faces. -/
theorem outerFace_injective : Function.Injective (outerFace (τ := τ)) := by
  rintro ⟨t | _, a⟩ ⟨s | _, b⟩ h
  all_goals simp_all [outerFace]

/-- The gluing that the 1–4 move gives. -/
def star : TetrahedralGluing (τ ⊕ Fin 4) where
  partner := starPartner K
  vertexMap := starVertexMap K
  partner_partner f := by
    obtain ⟨g, rfl⟩ | ⟨k, l, h, rfl⟩ := exists_outerFace_or f
    · rw [starPartner_outerFace, starPartner_outerFace, K.partner_partner]
    · simp [starPartner, h, h.symm]
  partner_ne f := by
    obtain ⟨g, rfl⟩ | ⟨k, l, h, rfl⟩ := exists_outerFace_or f
    · rw [starPartner_outerFace]
      exact fun e => K.partner_ne g (outerFace_injective e)
    · simp [starPartner, h, h.symm]
  vertexMap_self f := by
    obtain ⟨g, rfl⟩ | ⟨k, l, h, rfl⟩ := exists_outerFace_or f
    · rw [starPartner_outerFace, starVertexMap_outerFace, outerFace_snd, outerFace_snd,
        K.vertexMap_self]
    · simp [starPartner, starVertexMap, h.symm]
  vertexMap_partner f := by
    obtain ⟨g, rfl⟩ | ⟨k, l, h, rfl⟩ := exists_outerFace_or f
    · rw [starPartner_outerFace, starVertexMap_outerFace, starVertexMap_outerFace,
        K.vertexMap_partner]
    · simp [starPartner, starVertexMap, h, h.symm, Equiv.swap_comm l k]

/-- The constructed gluing arises by the 1–4 move. -/
theorem isStarring_star : IsStarring K (star K) :=
  ⟨fun _ _ h => ⟨if_neg h.symm, if_neg h.symm⟩,
    fun f => ⟨starPartner_outerFace K f, starVertexMap_outerFace K f⟩⟩

end Exists

/-- The gluing carried along a bijection of the tetrahedra. -/
def reindex {σ σ' : Type u} (K : TetrahedralGluing σ) (e : σ ≃ σ') : TetrahedralGluing σ' where
  partner f := (e (K.partner (e.symm f.1, f.2)).1, (K.partner (e.symm f.1, f.2)).2)
  vertexMap f := K.vertexMap (e.symm f.1, f.2)
  partner_partner f := by simp [K.partner_partner]
  partner_ne f h := K.partner_ne (e.symm f.1, f.2)
    (Prod.ext (e.eq_symm_apply.2 (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
  vertexMap_self f := K.vertexMap_self _
  vertexMap_partner f := by simp [K.vertexMap_partner]

/-- Renaming the tetrahedra gives an isomorphic gluing. -/
theorem isIso_reindex {σ σ' : Type u} (K : TetrahedralGluing σ) (e : σ ≃ σ') :
    K.IsIso (reindex K e) :=
  ⟨e, fun _ => 1, fun f => by simp [reindex]⟩

variable {σ σ' σ'' : Type u} {K : TetrahedralGluing σ} {L : TetrahedralGluing σ'}
  {N : TetrahedralGluing σ''}

/-- A 1–4 move can be made at every tetrahedron. -/
theorem exists_isOneFourMove [h : Nonempty σ] (K : TetrahedralGluing σ) :
    ∃ (σ' : Type u) (L : TetrahedralGluing σ'), IsOneFourMove K L := by
  classical
  obtain ⟨t⟩ := h
  let e : σ ≃ {s // s ≠ t} ⊕ Unit := (Equiv.sumCompl (· ≠ t)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.subtypeEquivRight fun s => not_ne_iff).trans
      (Equiv.ofUnique _ _)))
  exact ⟨_, _, _, _, _, isStarring_star (reindex K e), isIso_reindex K e, IsIso.refl _⟩

/-- A 1–4 move adds three tetrahedra. -/
theorem card_of_isOneFourMove [Finite σ] (h : IsOneFourMove K L) :
    Nat.card σ' = Nat.card σ + 3 := by
  obtain ⟨τ, K₀, L₀, -, ⟨e, -⟩, ⟨e', -⟩⟩ := h
  have : Finite (τ ⊕ Unit) := .of_equiv σ e
  have : Finite τ := Finite.of_injective (Sum.inl : τ → τ ⊕ Unit) Sum.inl_injective
  rw [Nat.card_congr e, Nat.card_congr e', Nat.card_sum, Nat.card_sum]
  simp

/-- A 2–3 move adds one tetrahedron. -/
theorem card_of_isTwoThreeMove [Finite σ] (h : K.IsTwoThreeMove L) :
    Nat.card σ' = Nat.card σ + 1 := by
  obtain ⟨τ, K₀, L₀, -, ⟨e, -⟩, ⟨e', -⟩⟩ := h
  have : Finite (τ ⊕ Fin 2) := .of_equiv σ e
  have : Finite τ := Finite.of_injective (Sum.inl : τ → τ ⊕ Fin 2) Sum.inl_injective
  rw [Nat.card_congr e, Nat.card_congr e', Nat.card_sum, Nat.card_sum]
  simp

/-- A 1–4 move keeps the glued space. -/
theorem nonempty_homeomorph_of_isOneFourMove (h : IsOneFourMove K L) :
    Nonempty (K.space ≃ₜ L.space) := by
  obtain ⟨τ, K₀, L₀, h, hK, hL⟩ := h
  obtain ⟨φ⟩ := nonempty_homeomorph_of_isStarring h
  obtain ⟨α, -⟩ := hK.exists_homeomorph
  obtain ⟨β, -⟩ := hL.exists_homeomorph
  exact ⟨(α.trans φ).trans β.symm⟩

/-! ### The boundary of the 4-simplex -/

/-- Two tetrahedra glued along all their faces by the identity: the double of a tetrahedron. -/
def double : TetrahedralGluing (Fin 1 ⊕ Unit) where
  partner f := (f.1.elim (fun _ => .inr ()) fun _ => .inl 0, f.2)
  vertexMap _ := 1
  partner_partner f := by rcases f with ⟨i | i, a⟩ <;> simp [Subsingleton.elim i 0]
  partner_ne f := by rcases f with ⟨i | i, a⟩ <;> simp
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- The vertices of the facet `i` of the 4-simplex are matched with those of the facet `j` by the
exchange of the vertices `i` and `j`. -/
def facetMap (i j : Fin 5) : Equiv.Perm (Fin 4) :=
  (finSuccAboveEquiv i).trans
    (((Equiv.swap i j).subtypeEquiv fun v => by simp [Equiv.swap_apply_eq_iff]).trans
      (finSuccAboveEquiv j).symm)

/-- The boundary of the 4-simplex with the vertices `0, …, 4`: the tetrahedron `i` has the vertices
other than `i`, in their order, and its face opposite the vertex `j` is the face of the tetrahedron
`j` opposite the vertex `i`. -/
def simplexBoundary : TetrahedralGluing (Fin 5) where
  partner f := (f.1.succAbove f.2, facetMap f.1 (f.1.succAbove f.2) f.2)
  vertexMap f := facetMap f.1 (f.1.succAbove f.2)
  partner_partner := by decide +kernel
  partner_ne := by decide +kernel
  vertexMap_self _ := rfl
  vertexMap_partner := by decide +kernel

/-- With one tetrahedron cut into four, the double of a tetrahedron is the boundary of the
4-simplex: the vertex `0` is the new one, and the label `a` of the old tetrahedron stands for the
vertex `a + 1`. -/
theorem relabel_star_double : (star double).relabel (finSumFinEquiv (m := 1) (n := 4))
    (Sum.elim 1 Fin.cycleRange) = simplexBoundary :=
  Patch.gluing_ext (by decide +kernel) (by decide +kernel)

/-- The boundary of the 4-simplex arises from the double of a tetrahedron by a 1–4 move. -/
theorem isOneFourMove_simplexBoundary : IsOneFourMove double simplexBoundary :=
  ⟨_, _, _, isStarring_star double, .refl _,
    (relabel_star_double ▸ isIso_relabel ..).symm⟩

/-! ### One move -/

/-- The inverse of a move is a move. -/
theorem isBistellarMove_comm : IsBistellarMove K L ↔ IsBistellarMove L K := by
  unfold IsBistellarMove
  tauto

/-- A move changes the number of tetrahedra by one or by three. -/
theorem card_of_isBistellarMove [Finite σ] [Finite σ'] (h : IsBistellarMove K L) :
    Nat.card σ' = Nat.card σ + 3 ∨ Nat.card σ = Nat.card σ' + 3 ∨
      Nat.card σ' = Nat.card σ + 1 ∨ Nat.card σ = Nat.card σ' + 1 :=
  h.imp card_of_isOneFourMove fun h => h.imp card_of_isOneFourMove fun h =>
    h.imp card_of_isTwoThreeMove card_of_isTwoThreeMove

/-- A move keeps the glued space. -/
theorem nonempty_homeomorph_of_isBistellarMove (h : IsBistellarMove K L) :
    Nonempty (K.space ≃ₜ L.space) := by
  rcases h with h | h | h | h
  · exact nonempty_homeomorph_of_isOneFourMove h
  · exact (nonempty_homeomorph_of_isOneFourMove h).map Homeomorph.symm
  · exact h.exists_homeomorph.elim fun φ _ => ⟨φ.symm⟩
  · exact h.exists_homeomorph.elim fun φ _ => ⟨φ⟩

/-! ### Sequences of moves -/

/-- Gluings that are connected under the four moves have homeomorphic spaces. -/
theorem nonempty_homeomorph_of_isBistellarEquivalent (h : IsBistellarEquivalent K L) :
    Nonempty (K.space ≃ₜ L.space) := by
  have key (P : Σ σ : Type u, TetrahedralGluing σ) (hP : Relation.ReflTransGen
      (fun P Q : Σ σ : Type u, TetrahedralGluing σ => P.2.IsIso Q.2 ∨ IsBistellarMove P.2 Q.2)
      ⟨σ, K⟩ P) : Nonempty (K.space ≃ₜ P.2.space) := by
    induction hP with
    | refl => exact ⟨.refl _⟩
    | tail _ h ih =>
      obtain ⟨φ⟩ := ih
      rcases h with h | h
      · exact h.exists_homeomorph.elim fun ψ _ => ⟨φ.trans ψ⟩
      · exact (nonempty_homeomorph_of_isBistellarMove h).map φ.trans
  exact key _ h

/-- Being connected under the four moves is an equivalence. -/
theorem equivalence_isBistellarEquivalent :
    Equivalence fun P Q : Σ σ : Type u, TetrahedralGluing σ => IsBistellarEquivalent P.2 Q.2 where
  refl _ := .refl
  symm h := (@Relation.ReflTransGen.stdSymm _ _
    ⟨fun _ _ h => h.imp IsIso.symm isBistellarMove_comm.1⟩).symm _ _ h
  trans := .trans

/-- Being connected under 2–3 and 3–2 moves is an equivalence. -/
theorem equivalence_isTwoThreeEquivalent :
    Equivalence fun P Q : Σ σ : Type u, TetrahedralGluing σ => IsTwoThreeEquivalent P.2 Q.2 where
  refl _ := .refl
  symm h := (@Relation.ReflTransGen.stdSymm _ _ ⟨fun _ _ h => h.imp IsIso.symm Or.symm⟩).symm _ _ h
  trans := .trans

/-- Gluings connected under 2–3 and 3–2 moves are connected under the four moves. -/
theorem isBistellarEquivalent_of_isTwoThreeEquivalent (h : IsTwoThreeEquivalent K L) :
    IsBistellarEquivalent K L :=
  Relation.ReflTransGen.mono (fun _ _ h => Or.imp id (fun h => .inr (.inr h)) h) _ _ h

/-- No 2–3 or 3–2 move can be made on a single tetrahedron, so a gluing connected to it under these
moves is isomorphic to it. -/
theorem isIso_of_isTwoThreeEquivalent [hσ : Subsingleton σ] (h : IsTwoThreeEquivalent K L) :
    K.IsIso L := by
  have key (P : Σ σ : Type u, TetrahedralGluing σ) (hP : Relation.ReflTransGen
      (fun P Q : Σ σ : Type u, TetrahedralGluing σ =>
        P.2.IsIso Q.2 ∨ P.2.IsTwoThreeMove Q.2 ∨ Q.2.IsTwoThreeMove P.2) ⟨σ, K⟩ P) :
      K.IsIso P.2 := by
    induction hP with
    | refl => exact .refl _
    | tail _ h ih =>
      obtain ⟨e, -⟩ := id ih
      rcases h with h | ⟨τ, K₀, L₀, -, ⟨d, -⟩, -⟩ | ⟨τ, K₀, L₀, -, -, ⟨d, -⟩⟩
      · exact ih.trans h
      · have := (e.trans d).symm.subsingleton
        exact absurd (Sum.inr_injective (this.elim (.inr 0) (.inr 1))) zero_ne_one
      · have := (e.trans d).symm.subsingleton
        exact absurd (Sum.inr_injective (this.elim (.inr 0) (.inr 1))) zero_ne_one
  exact key _ h

/-- A single tetrahedron with its faces glued is connected under the four moves, but not under the
2–3 and 3–2 moves, to the gluing that arises by the 1–4 move. -/
theorem not_isTwoThreeEquivalent_of_isOneFourMove [Unique σ] (h : IsOneFourMove K L) :
    IsBistellarEquivalent K L ∧ ¬ IsTwoThreeEquivalent K L := by
  refine ⟨.single (.inr (.inl h)), fun h' => ?_⟩
  obtain ⟨e, -⟩ := isIso_of_isTwoThreeEquivalent h'
  have h1 := card_of_isOneFourMove h
  rw [← Nat.card_congr e] at h1
  omega

end Published2.GluingMoves.Sanity
