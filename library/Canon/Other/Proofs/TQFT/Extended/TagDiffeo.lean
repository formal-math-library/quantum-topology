import Canon.Other.Proofs.TQFT.Extended.DiffeoAlong
import Canon.Other.Proofs.TQFT.Extended.Sum

/-!
# Diffeomorphisms between disjoint unions

A disjoint union by tagging is a coproduct for signed maps: maps out of the two summands combine to
one out of the union. This gives the disjoint union of diffeomorphisms and the diffeomorphisms
which rebracket, exchange and drop the empty summand, at the levels of point sets, curves and
surfaces. The latter three keep time and height.

## Main definitions

* `SignedSubmanifold.Tagging.desc`: the map out of a union given by maps out of the summands.
* `SignedSubmanifold.Tagging.assocMap`, `assocInvMap`, `braidMap`: rebracketing and exchange.
* `MooreBordism.Diffeo.disjUnion`, `MooreBordism.Diffeo.associator`, `braiding`, `leftUnitor`,
  `rightUnitor`: the diffeomorphisms of bordisms.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

namespace SignedSubmanifold

namespace Tagging

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W] {ε : Type*} [InvolutiveNeg ε]
  {d : ℕ} (T : Tagging V V') {M N : SignedSubmanifold ε d V} {P : SignedSubmanifold ε d W}

/-- The map out of a union given by maps out of the two summands. -/
def desc (f g : V → W) (q : V') : W :=
  open scoped Classical in
  if q ∈ T.left.target then f (T.left.invFun q) else g (T.right.invFun q)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The combined map on the first copy. -/
theorem desc_left (f g : V → W) (x : V) : T.desc f g (T.left.toFun x) = f x := by
  have hx : x ∈ T.left.source := T.source_left.symm ▸ trivial
  simp [desc, T.left.map_source x hx, T.left.left_inv x hx]

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The combined map on the second copy. -/
theorem desc_right (f g : V → W) (x : V) : T.desc f g (T.right.toFun x) = g x := by
  have hx : x ∈ T.right.source := T.source_right.symm ▸ trivial
  simp [desc, disjoint_right.1 T.disjoint (T.right.map_source x hx), T.right.left_inv x hx]

/-- Signed maps out of the summands combine to one out of the union. -/
theorem isSignedMap_desc {f g : V → W} (hf : IsSignedMap f M P) (hg : IsSignedMap g N P) :
    IsSignedMap (T.desc f g) (T.union M N) P := by
  refine .of_local ?_ ?_
  · rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [T.desc_left]
      exact hf.1 hx
    · rw [T.desc_right]
      exact hg.1 hx
  · rintro p (hp | hp)
    · refine ⟨M.map T.left (T.subset_left M), P, f ∘ T.left.invFun,
        hf.comp (isSignedMap_map_inv _ _), ?_, fun v a h => h⟩
      filter_upwards [T.left.isOpen_target.mem_nhds (T.mem_target_left hp)] with q hq
      exact ⟨(T.agreeOn_union_left M N q hq).1, (T.agreeOn_union_left M N q hq).2,
        fun _ => if_pos hq⟩
    · refine ⟨N.map T.right (T.subset_right N), P, g ∘ T.right.invFun,
        hg.comp (isSignedMap_map_inv _ _), ?_, fun v a h => h⟩
      filter_upwards [T.right.isOpen_target.mem_nhds (T.mem_target_right hp)] with q hq
      exact ⟨(T.agreeOn_union_right M N q hq).1, (T.agreeOn_union_right M N q hq).2,
        fun _ => if_neg (disjoint_right.1 T.disjoint hq)⟩

/-- The first tag is a signed map into the union. -/
theorem isSignedMap_left (M N : SignedSubmanifold ε d V) :
    IsSignedMap T.left.toFun M (T.union M N) :=
  have h := isSignedMap_map T.left (T.subset_left M)
  ⟨fun _ hx => Or.inl (h.1 hx), h.2.1, fun p v a hv => Or.inl (h.2.2 p v a hv)⟩

/-- The second tag is a signed map into the union. -/
theorem isSignedMap_right (M N : SignedSubmanifold ε d V) :
    IsSignedMap T.right.toFun N (T.union M N) :=
  have h := isSignedMap_map T.right (T.subset_right N)
  ⟨fun _ hx => Or.inr (h.1 hx), h.2.1, fun p v a hv => Or.inr (h.2.2 p v a hv)⟩

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- Maps which keep the coordinate of the line combine to one which keeps it. -/
theorem prodId_desc (f g : V → W) :
    T.prodId.desc (Prod.map id f) (Prod.map id g) =
      (Prod.map id (T.desc f g) : ℝ × V' → ℝ × W) := by
  funext q
  by_cases h : q.2 ∈ T.left.target
  · simp [desc, prodId, h, Prod.map]
  · simp [desc, prodId, h, Prod.map]

/-- Maps which keep the coordinate of the line have a union which keeps it. -/
theorem prodId_unionMap (f g : V → V) :
    T.prodId.unionMap (Prod.map id f) (Prod.map id g) =
      (Prod.map id (T.unionMap f g) : ℝ × V' → ℝ × V') := by
  funext q
  by_cases h : q.2 ∈ T.left.target
  · simp [unionMap, prodId, h, Prod.map]
  · simp [unionMap, prodId, h, Prod.map]

end Tagging

namespace Tagging

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε : Type*} [InvolutiveNeg ε]
  {d : ℕ} (T : Tagging V V) {M N P E : SignedSubmanifold ε d V}

/-- Rebracketing, from `(M ⊔ N) ⊔ P` to `M ⊔ (N ⊔ P)`. -/
def assocMap : V → V :=
  T.desc (T.desc T.left.toFun (T.right.toFun ∘ T.left.toFun)) (T.right.toFun ∘ T.right.toFun)

/-- Rebracketing, from `M ⊔ (N ⊔ P)` to `(M ⊔ N) ⊔ P`. -/
def assocInvMap : V → V :=
  T.desc (T.left.toFun ∘ T.left.toFun) (T.desc (T.left.toFun ∘ T.right.toFun) T.right.toFun)

/-- The exchange of the two summands. -/
def braidMap : V → V := T.desc T.right.toFun T.left.toFun

/-- Rebracketing is a signed map. -/
theorem isSignedMap_assocMap (M N P : SignedSubmanifold ε d V) :
    IsSignedMap T.assocMap (T.union (T.union M N) P) (T.union M (T.union N P)) :=
  T.isSignedMap_desc
    (T.isSignedMap_desc (T.isSignedMap_left _ _)
      ((T.isSignedMap_right _ _).comp (T.isSignedMap_left _ _)))
    ((T.isSignedMap_right _ _).comp (T.isSignedMap_right _ _))

/-- Rebracketing backwards is a signed map. -/
theorem isSignedMap_assocInvMap (M N P : SignedSubmanifold ε d V) :
    IsSignedMap T.assocInvMap (T.union M (T.union N P)) (T.union (T.union M N) P) :=
  T.isSignedMap_desc ((T.isSignedMap_left _ _).comp (T.isSignedMap_left _ _))
    (T.isSignedMap_desc ((T.isSignedMap_left _ _).comp (T.isSignedMap_right _ _))
      (T.isSignedMap_right _ _))

/-- The exchange is a signed map. -/
theorem isSignedMap_braidMap (M N : SignedSubmanifold ε d V) :
    IsSignedMap T.braidMap (T.union M N) (T.union N M) :=
  T.isSignedMap_desc (T.isSignedMap_right _ _) (T.isSignedMap_left _ _)

/-- The two rebracketings are inverse on a union of three. -/
theorem leftInvOn_assocInvMap (M N P : SignedSubmanifold ε d V) :
    LeftInvOn T.assocInvMap T.assocMap (T.union (T.union M N) P).carrier := by
  rintro q (⟨y, hy, rfl⟩ | ⟨x, -, rfl⟩)
  · rcases hy with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;>
      simp [assocMap, assocInvMap, T.desc_left, T.desc_right]
  · simp [assocMap, assocInvMap, T.desc_right]

/-- The two rebracketings are inverse on a union of three. -/
theorem leftInvOn_assocMap (M N P : SignedSubmanifold ε d V) :
    LeftInvOn T.assocMap T.assocInvMap (T.union M (T.union N P)).carrier := by
  rintro q (⟨x, -, rfl⟩ | ⟨y, hy, rfl⟩)
  · simp [assocMap, assocInvMap, T.desc_left]
  · rcases hy with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;>
      simp [assocMap, assocInvMap, T.desc_left, T.desc_right]

/-- The exchange is its own inverse on a union. -/
theorem leftInvOn_braidMap (M N : SignedSubmanifold ε d V) :
    LeftInvOn T.braidMap T.braidMap (T.union M N).carrier := by
  rintro q (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;> simp [braidMap, T.desc_left, T.desc_right]

/-- A signed submanifold without points has every map as a signed map out of it. -/
theorem isSignedMap_of_carrier_eq_empty {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : SignedSubmanifold ε d W} (hE : E.carrier = ∅) (f : V → W) : IsSignedMap f E P := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun p v a h => ?_⟩
  · rw [hE] at hx; exact hx.elim
  · rw [hE] at hx; exact hx.elim
  · have := (E.isTangentFrame h).1
    rw [hE] at this; exact this.elim

/-- Dropping an empty first summand is inverse to the second tag. -/
theorem leftInvOn_right_desc (hE : E.carrier = ∅) :
    LeftInvOn T.right.toFun (T.desc id id) (T.union E M).carrier := by
  rintro q (⟨x, hx, rfl⟩ | ⟨x, -, rfl⟩)
  · rw [hE] at hx; exact hx.elim
  · simp [T.desc_right]

/-- Dropping an empty second summand is inverse to the first tag. -/
theorem leftInvOn_left_desc (hE : E.carrier = ∅) :
    LeftInvOn T.left.toFun (T.desc id id) (T.union M E).carrier := by
  rintro q (⟨x, -, rfl⟩ | ⟨x, hx, rfl⟩)
  · simp [T.desc_left]
  · rw [hE] at hx; exact hx.elim

/-- Rebracketing keeps the coordinate of the line. -/
theorem prodId_assocMap : T.prodId.assocMap = (Prod.map id T.assocMap : ℝ × V → ℝ × V) := by
  simp only [assocMap, ← prodId_desc]
  rfl

/-- Rebracketing backwards keeps the coordinate of the line. -/
theorem prodId_assocInvMap :
    T.prodId.assocInvMap = (Prod.map id T.assocInvMap : ℝ × V → ℝ × V) := by
  simp only [assocInvMap, ← prodId_desc]
  rfl

/-- The exchange keeps the coordinate of the line. -/
theorem prodId_braidMap : T.prodId.braidMap = (Prod.map id T.braidMap : ℝ × V → ℝ × V) := by
  simp only [braidMap, ← prodId_desc]
  rfl

/-- Dropping an empty summand keeps the coordinate of the line. -/
theorem prodId_desc_id : T.prodId.desc id id = (Prod.map id (T.desc id id) : ℝ × V → ℝ × V) := by
  rw [← prodId_desc, Prod.map_id]

end Tagging

end SignedSubmanifold

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {X Y X' Y' X'' Y'' X₁ Y₁ X₁' Y₁' : BordismPoints ε}

/-- A map that commutes with translation on each tagged copy and keeps far out parts far out
does so on the union. -/
theorem isShiftAtEnds_unionMap {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (T : Tagging V V') {π : V → ℝ} {π' : V' → ℝ}
    {e : V} {e' : V'} {f g : V → V} {S S' : Set V}
    (hl : ∀ x, π' (T.left.toFun x) = π x) (hr : ∀ x, π' (T.right.toFun x) = π x)
    (hl' : ∀ (x : V) (a : ℝ), T.left.toFun (x + a • e) = T.left.toFun x + a • e')
    (hr' : ∀ (x : V) (a : ℝ), T.right.toFun (x + a • e) = T.right.toFun x + a • e')
    (hf : IsShiftAtEnds π e f S) (hg : IsShiftAtEnds π e g S') :
    IsShiftAtEnds π' e' (T.unionMap f g) (T.left.toFun '' S ∪ T.right.toFun '' S') := by
  intro R'
  obtain ⟨R, hR⟩ := hf R'
  obtain ⟨r, hr''⟩ := hg R'
  refine ⟨max R r, ?_⟩
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · simp only [T.unionMap_left, hl, ← hl']
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := (hR x hx).1 ((le_max_left R r).trans_lt h)
      exact ⟨h1, fun a ha => by rw [h2 a ha]⟩
    · obtain ⟨h1, h2⟩ := (hR x hx).2 (h.trans_le (neg_le_neg (le_max_left R r)))
      exact ⟨h1, fun a ha => by rw [h2 a ha]⟩
  · simp only [T.unionMap_right, hr, ← hr']
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := (hr'' x hx).1 ((le_max_right R r).trans_lt h)
      exact ⟨h1, fun a ha => by rw [h2 a ha]⟩
    · obtain ⟨h1, h2⟩ := (hr'' x hx).2 (h.trans_le (neg_le_neg (le_max_right R r)))
      exact ⟨h1, fun a ha => by rw [h2 a ha]⟩

/-- The tags of curves commute with translation in time. -/
theorem prodId_toFun_add (G : Retractable BordismAmbient BordismAmbient) (x : ℝ × BordismAmbient)
    (a : ℝ) : G.prodId.toFun (x + a • (1, 0)) = G.prodId.toFun x + a • (1, 0) := by
  simp

/-- The tags of surfaces commute with translation in time. -/
theorem prodId_prodId_toFun_add (G : Retractable BordismAmbient BordismAmbient)
    (x : SurfaceAmbient) (a : ℝ) :
    G.prodId.prodId.toFun (x + a • (0, (1, 0))) = G.prodId.prodId.toFun x + a • (0, (1, 0)) := by
  simp

/-- A map which keeps height and time commutes with translation in time. -/
theorem isShiftAtEnds_map_position (f : BordismAmbient → BordismAmbient)
    (C : Set (ℝ × BordismAmbient)) :
    IsShiftAtEnds Prod.fst (1, 0) (Prod.map id f) C := fun R' =>
  ⟨R', fun _ _ => ⟨fun h => ⟨h, fun a _ => by simp [Prod.ext_iff]⟩,
    fun h => ⟨h, fun a _ => by simp [Prod.ext_iff]⟩⟩⟩

namespace MooreBordism.Diffeo

variable {M : MooreBordism X Y} {M' : MooreBordism X' Y'} {N : MooreBordism X₁ Y₁}
  {N' : MooreBordism X₁' Y₁'}

/-- The disjoint union of two diffeomorphisms of bordisms. -/
@[simps]
def disjUnion (φ : M.Diffeo N) (ψ : M'.Diffeo N') : (M.disjUnion M').Diffeo (N.disjUnion N') where
  toFun := pointTags.prodId.unionMap φ.toFun ψ.toFun
  invFun := pointTags.prodId.unionMap φ.invFun ψ.invFun
  isSignedMap_toFun := pointTags.prodId.isSignedMap_unionMap φ.isSignedMap_toFun ψ.isSignedMap_toFun
  isSignedMap_invFun :=
    pointTags.prodId.isSignedMap_unionMap φ.isSignedMap_invFun ψ.isSignedMap_invFun
  left_inv := by
    rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp [Tagging.unionMap_left, φ.left_inv hx]
    · simp [Tagging.unionMap_right, ψ.left_inv hx]
  right_inv := by
    rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp [Tagging.unionMap_left, φ.right_inv hx]
    · simp [Tagging.unionMap_right, ψ.right_inv hx]
  shift_toFun := isShiftAtEnds_unionMap _ (fun _ => rfl) (fun _ => rfl)
    (prodId_toFun_add _) (prodId_toFun_add _) φ.shift_toFun ψ.shift_toFun
  shift_invFun := isShiftAtEnds_unionMap _ (fun _ => rfl) (fun _ => rfl)
    (prodId_toFun_add _) (prodId_toFun_add _) φ.shift_invFun ψ.shift_invFun

/-- The diffeomorphism given by mutually inverse maps of positions. -/
@[simps]
def ofPosition (f g : BordismAmbient → BordismAmbient)
    (hf : IsSignedMap (Prod.map id f) M.toSubmanifold N.toSubmanifold)
    (hg : IsSignedMap (Prod.map id g) N.toSubmanifold M.toSubmanifold)
    (hgf : LeftInvOn (Prod.map id g) (Prod.map id f) M.toSubmanifold.carrier)
    (hfg : LeftInvOn (Prod.map id f) (Prod.map id g) N.toSubmanifold.carrier) : M.Diffeo N where
  toFun := Prod.map id f
  invFun := Prod.map id g
  isSignedMap_toFun := hf
  isSignedMap_invFun := hg
  left_inv := hgf
  right_inv := hfg
  shift_toFun := isShiftAtEnds_map_position f _
  shift_invFun := isShiftAtEnds_map_position g _

variable (M M') (M'' : MooreBordism X'' Y'')

/-- Rebracketing a disjoint union of three bordisms, keeping time. -/
@[simps!]
def associator : ((M.disjUnion M').disjUnion M'').Diffeo (M.disjUnion (M'.disjUnion M'')) :=
  ofPosition pointTags.assocMap pointTags.assocInvMap
    (Tagging.prodId_assocMap pointTags ▸ pointTags.prodId.isSignedMap_assocMap _ _ _)
    (Tagging.prodId_assocInvMap pointTags ▸ pointTags.prodId.isSignedMap_assocInvMap _ _ _)
    (Tagging.prodId_assocMap pointTags ▸ Tagging.prodId_assocInvMap pointTags ▸
      pointTags.prodId.leftInvOn_assocInvMap _ _ _)
    (Tagging.prodId_assocMap pointTags ▸ Tagging.prodId_assocInvMap pointTags ▸
      pointTags.prodId.leftInvOn_assocMap _ _ _)

/-- The exchange of the summands of a disjoint union of two bordisms, keeping time. -/
@[simps!]
def braiding : (M.disjUnion M').Diffeo (M'.disjUnion M) :=
  ofPosition pointTags.braidMap pointTags.braidMap
    (Tagging.prodId_braidMap pointTags ▸ pointTags.prodId.isSignedMap_braidMap _ _)
    (Tagging.prodId_braidMap pointTags ▸ pointTags.prodId.isSignedMap_braidMap _ _)
    (Tagging.prodId_braidMap pointTags ▸ pointTags.prodId.leftInvOn_braidMap _ _)
    (Tagging.prodId_braidMap pointTags ▸ pointTags.prodId.leftInvOn_braidMap _ _)

/-- Dropping an empty bordism on the left. -/
@[simps!]
def leftUnitor :
    ((MooreBordism.id (BordismPoints.empty (ε := ε))).disjUnion M).Diffeo M :=
  ofPosition (pointTags.desc id id) pointTags.right.toFun
    (Tagging.prodId_desc_id pointTags ▸ pointTags.prodId.isSignedMap_desc
      (Tagging.isSignedMap_of_carrier_eq_empty prod_empty _) (isSignedMap_id _))
    (pointTags.prodId.isSignedMap_right _ _)
    (Tagging.prodId_desc_id pointTags ▸ pointTags.prodId.leftInvOn_right_desc prod_empty)
    (fun q _ => Prod.ext rfl (pointTags.desc_right _ _ q.2))

/-- Dropping an empty bordism on the right. -/
@[simps!]
def rightUnitor :
    (M.disjUnion (MooreBordism.id (BordismPoints.empty (ε := ε)))).Diffeo M :=
  ofPosition (pointTags.desc id id) pointTags.left.toFun
    (Tagging.prodId_desc_id pointTags ▸ pointTags.prodId.isSignedMap_desc
      (isSignedMap_id _) (Tagging.isSignedMap_of_carrier_eq_empty prod_empty _))
    (pointTags.prodId.isSignedMap_left _ _)
    (Tagging.prodId_desc_id pointTags ▸ pointTags.prodId.leftInvOn_left_desc prod_empty)
    (fun q _ => Prod.ext rfl (pointTags.desc_left _ _ q.2))

end MooreBordism.Diffeo

namespace TwoBordism

variable {M N : MooreBordism X Y} {M' N' : MooreBordism X' Y'} {M₁ N₁ : MooreBordism X₁ Y₁}
  {M₁' N₁' : MooreBordism X₁' Y₁'} {M'' N'' : MooreBordism X'' Y''}

/-- Maps with boundaries on two summands have as union one with the unions as boundaries. -/
theorem HasBoundary.unionMap {f f' : SurfaceAmbient → SurfaceAmbient} {C C' : Set SurfaceAmbient}
    {a b a' b' : ℝ × BordismAmbient → ℝ × BordismAmbient} (hf : HasBoundary f C a b)
    (hf' : HasBoundary f' C' a' b') :
    HasBoundary (pointTags.prodId.prodId.unionMap f f')
      (pointTags.prodId.prodId.left.toFun '' C ∪ pointTags.prodId.prodId.right.toFun '' C')
      (pointTags.prodId.unionMap a a') (pointTags.prodId.unionMap b b') := by
  refine ⟨?_, ?_, ?_, isShiftAtEnds_unionMap _ (fun _ => rfl) (fun _ => rfl)
    (prodId_prodId_toFun_add _) (prodId_prodId_toFun_add _) hf.shift hf'.shift⟩
  · obtain ⟨R, h⟩ := hf.bottom
    obtain ⟨R', h'⟩ := hf'.bottom
    refine ⟨min R R', ?_⟩
    rw [← Tagging.prodId_unionMap]
    rintro _ ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, hq⟩
    · rw [Tagging.unionMap_left, Tagging.unionMap_left,
        h ⟨hx, (show x.1 < min R R' from hq).trans_le (min_le_left _ _)⟩]
    · rw [Tagging.unionMap_right, Tagging.unionMap_right,
        h' ⟨hx, (show x.1 < min R R' from hq).trans_le (min_le_right _ _)⟩]
  · obtain ⟨R, h⟩ := hf.top
    obtain ⟨R', h'⟩ := hf'.top
    refine ⟨max R R', ?_⟩
    rw [← Tagging.prodId_unionMap]
    rintro _ ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, hq⟩
    · rw [Tagging.unionMap_left, Tagging.unionMap_left,
        h ⟨hx, (le_max_left R R').trans_lt (show max R R' < x.1 from hq)⟩]
    · rw [Tagging.unionMap_right, Tagging.unionMap_right,
        h' ⟨hx, (le_max_right R R').trans_lt (show max R R' < x.1 from hq)⟩]
  · obtain ⟨R, h⟩ := hf.height
    obtain ⟨R', h'⟩ := hf'.height
    refine ⟨max R R', ?_⟩
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hq
    · rw [Tagging.unionMap_left]
      exact h x hx ((le_max_left R R').trans_lt hq)
    · rw [Tagging.unionMap_right]
      exact h' x hx ((le_max_right R R').trans_lt hq)

/-- Disjoint unions of diffeomorphic 2-bordisms are diffeomorphic along the disjoint unions. -/
theorem IsDiffeomorphicAlong.disjUnion {φ : M.Diffeo M₁} {ψ : N.Diffeo N₁} {φ' : M'.Diffeo M₁'}
    {ψ' : N'.Diffeo N₁'} {S : TwoBordism M N} {S₁ : TwoBordism M₁ N₁} {S' : TwoBordism M' N'}
    {S₁' : TwoBordism M₁' N₁'} (h : IsDiffeomorphicAlong φ ψ S S₁)
    (h' : IsDiffeomorphicAlong φ' ψ' S' S₁') :
    IsDiffeomorphicAlong (φ.disjUnion φ') (ψ.disjUnion ψ') (S.disjUnion S')
      (S₁.disjUnion S₁') := by
  obtain ⟨f, g, hf, hg, hgf, hfg, bf, bg⟩ := h
  obtain ⟨f', g', hf', hg', hgf', hfg', bf', bg'⟩ := h'
  refine ⟨_, _, pointTags.prodId.prodId.isSignedMap_unionMap hf hf',
    pointTags.prodId.prodId.isSignedMap_unionMap hg hg', ?_, ?_, bf.unionMap bf',
    bg.unionMap bg'⟩
  · rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp [Tagging.unionMap_left, hgf hx]
    · simp [Tagging.unionMap_right, hgf' hx]
  · rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp [Tagging.unionMap_left, hfg hx]
    · simp [Tagging.unionMap_right, hfg' hx]

/-- A map which keeps height and time has the same map at both ends. -/
theorem hasBoundary_map_position (f : BordismAmbient → BordismAmbient) (C : Set SurfaceAmbient) :
    HasBoundary (Prod.map id (Prod.map id f)) C (Prod.map id f) (Prod.map id f) :=
  ⟨⟨0, fun _ _ => rfl⟩, ⟨0, fun _ _ => rfl⟩, ⟨0, fun _ _ _ => rfl⟩, fun R' =>
    ⟨R', fun _ _ => ⟨fun h => ⟨h, fun a _ => by simp [Prod.ext_iff]⟩,
      fun h => ⟨h, fun a _ => by simp [Prod.ext_iff]⟩⟩⟩⟩

/-- Rebracketed disjoint unions of 2-bordisms are diffeomorphic along the rebracketings. -/
theorem isDiffeomorphicAlong_associator (S : TwoBordism M N) (S' : TwoBordism M' N')
    (S'' : TwoBordism M'' N'') :
    IsDiffeomorphicAlong (MooreBordism.Diffeo.associator M M' M'')
      (MooreBordism.Diffeo.associator N N' N'') ((S.disjUnion S').disjUnion S'')
      (S.disjUnion (S'.disjUnion S'')) := by
  refine ⟨Prod.map id (Prod.map id pointTags.assocMap),
    Prod.map id (Prod.map id pointTags.assocInvMap), ?_, ?_, ?_, ?_, hasBoundary_map_position _ _,
    hasBoundary_map_position _ _⟩ <;>
    simp only [← Tagging.prodId_assocMap, ← Tagging.prodId_assocInvMap]
  exacts [pointTags.prodId.prodId.isSignedMap_assocMap _ _ _,
    pointTags.prodId.prodId.isSignedMap_assocInvMap _ _ _,
    pointTags.prodId.prodId.leftInvOn_assocInvMap _ _ _,
    pointTags.prodId.prodId.leftInvOn_assocMap _ _ _]

/-- Exchanged disjoint unions of 2-bordisms are diffeomorphic along the exchanges. -/
theorem isDiffeomorphicAlong_braiding (S : TwoBordism M N) (S' : TwoBordism M' N') :
    IsDiffeomorphicAlong (MooreBordism.Diffeo.braiding M M')
      (MooreBordism.Diffeo.braiding N N') (S.disjUnion S') (S'.disjUnion S) := by
  refine ⟨Prod.map id (Prod.map id pointTags.braidMap),
    Prod.map id (Prod.map id pointTags.braidMap), ?_, ?_, ?_, ?_, hasBoundary_map_position _ _,
    hasBoundary_map_position _ _⟩ <;>
    simp only [← Tagging.prodId_braidMap]
  exacts [pointTags.prodId.prodId.isSignedMap_braidMap _ _,
    pointTags.prodId.prodId.isSignedMap_braidMap _ _,
    pointTags.prodId.prodId.leftInvOn_braidMap _ _,
    pointTags.prodId.prodId.leftInvOn_braidMap _ _]

/-- A disjoint union with the empty 2-bordism on the left is diffeomorphic to the other summand. -/
theorem isDiffeomorphicAlong_leftUnitor (S : TwoBordism M N) :
    IsDiffeomorphicAlong (MooreBordism.Diffeo.leftUnitor M) (MooreBordism.Diffeo.leftUnitor N)
      ((TwoBordism.id (MooreBordism.id (BordismPoints.empty (ε := ε)))).disjUnion S) S := by
  have hE : (TwoBordism.id (MooreBordism.id
      (BordismPoints.empty (ε := ε)))).toSubmanifold.carrier = ∅ :=
    (congrArg (univ ×ˢ ·) prod_empty).trans prod_empty
  refine ⟨Prod.map id (Prod.map id (pointTags.desc id id)),
    Prod.map id (Prod.map id pointTags.right.toFun), ?_,
    pointTags.prodId.prodId.isSignedMap_right _ _,
    ?_, fun q _ => Prod.ext rfl (Prod.ext rfl (pointTags.desc_right _ _ q.2.2)),
    hasBoundary_map_position _ _, hasBoundary_map_position _ _⟩ <;>
    rw [← Tagging.prodId_desc_id, ← Tagging.prodId_desc_id]
  exacts [pointTags.prodId.prodId.isSignedMap_desc (Tagging.isSignedMap_of_carrier_eq_empty hE _)
    (isSignedMap_id _), pointTags.prodId.prodId.leftInvOn_right_desc hE]

/-- A disjoint union with the empty 2-bordism on the right is diffeomorphic to the other summand. -/
theorem isDiffeomorphicAlong_rightUnitor (S : TwoBordism M N) :
    IsDiffeomorphicAlong (MooreBordism.Diffeo.rightUnitor M) (MooreBordism.Diffeo.rightUnitor N)
      (S.disjUnion (TwoBordism.id (MooreBordism.id (BordismPoints.empty (ε := ε))))) S := by
  have hE : (TwoBordism.id (MooreBordism.id
      (BordismPoints.empty (ε := ε)))).toSubmanifold.carrier = ∅ :=
    (congrArg (univ ×ˢ ·) prod_empty).trans prod_empty
  refine ⟨Prod.map id (Prod.map id (pointTags.desc id id)),
    Prod.map id (Prod.map id pointTags.left.toFun), ?_,
    pointTags.prodId.prodId.isSignedMap_left _ _,
    ?_, fun q _ => Prod.ext rfl (Prod.ext rfl (pointTags.desc_left _ _ q.2.2)),
    hasBoundary_map_position _ _, hasBoundary_map_position _ _⟩ <;>
    rw [← Tagging.prodId_desc_id, ← Tagging.prodId_desc_id]
  exacts [pointTags.prodId.prodId.isSignedMap_desc (isSignedMap_id _)
    (Tagging.isSignedMap_of_carrier_eq_empty hE _), pointTags.prodId.prodId.leftInvOn_left_desc hE]

end TwoBordism

end Canon
