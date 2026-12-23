import Canon.Lemmas.Links2.Voltage.DerivedSurface
import Canon.Lemmas.Surface.IdealRealization.Connected
import Canon.Published2.Voltage.DerivedSurface

/-!
# Tests for the derived surface of a voltage assignment

The projection of the derived surface is a covering map whose fibres are the set of sheets, and
crossing a side leads from sheet to sheet as the voltage says.  Every voltage assignment on the
dual graph of the triangles comes from voltages on the sides.  A triangle with two of its sides
glued is a punctured disc: its derived surface for the shift of the integers is connected, and for
the identity it is not.
-/

namespace Published2.Voltage.DerivedSurfaceSanity

open Surface Surface.IdealRealization

section General

variable {F E X : Type*} {side : F → Fin 3 → E}

theorem isCoveringMap (hs : SideLeTwo side) (σ : F → Fin 3 → Equiv.Perm X) :
    IsCoveringMap (proj side σ) :=
  isCoveringMap_proj hs

/-- The points over a point of a triangle are numbered by the sheets. -/
theorem fibre_bijective (hs : SideLeTwo side) (σ : F → Fin 3 → Equiv.Perm X) (f : F)
    (x : idealTriangle) :
    Function.Bijective fun i : X =>
      (⟨mk (derivedSide side σ) (f, i) x, rfl⟩ : proj side σ ⁻¹' {mk side f x}) := by
  refine ⟨fun i j h => ?_, fun ⟨w, hw⟩ => ?_⟩
  · rcases (mk_eq_mk_iff (sideLeTwo_derivedSide hs)).1 (congrArg Subtype.val h) with
      ⟨h, -⟩ | ⟨k, l, -, h, hk, hl, -⟩
    · exact congrArg Prod.snd h
    · obtain rfl := side_unique x.2 hk hl
      exact (σ f k).injective (congrArg Prod.snd h)
  · obtain ⟨i, rfl⟩ := (proj_eq_mk_iff hs).1 hw
    exact ⟨i, rfl⟩

/-- The edge of the derived surface on the copy `j` of the edge `e` is the common side of the
triangles that the voltages lead to it. -/
theorem derivedSide_eq_iff (σ : F → Fin 3 → Equiv.Perm X) (f g : F) (k l : Fin 3) (i j : X) :
    derivedSide side σ (f, i) k = derivedSide side σ (g, j) l ↔
      side f k = side g l ∧ ((σ g l)⁻¹ * σ f k) i = j := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
  exact Prod.mk_inj

/-- Every voltage assignment `τ` on the dual graph, with inverse permutations for the two
directions of each edge, comes from voltages on the sides. -/
theorem exists_voltage (hs : SideLeTwo side) (τ : F → Fin 3 → Equiv.Perm X)
    (hτ : ∀ f k g l, (f, k) ≠ (g, l) → side f k = side g l → τ g l = (τ f k)⁻¹) :
    ∃ σ : F → Fin 3 → Equiv.Perm X, ∀ f k g l, (f, k) ≠ (g, l) → side f k = side g l →
      (σ g l)⁻¹ * σ f k = τ f k := by
  classical
  let q (p : F × Fin 3) : F × Fin 3 :=
    Set.rangeSplitting (fun p : F × Fin 3 => side p.1 p.2) ⟨_, p, rfl⟩
  have hq (p : F × Fin 3) : side (q p).1 (q p).2 = side p.1 p.2 :=
    Set.apply_rangeSplitting (fun p : F × Fin 3 => side p.1 p.2) _
  refine ⟨fun f k => if q (f, k) = (f, k) then 1 else τ f k, fun f k g l hne h => ?_⟩
  have hq' : q (f, k) = q (g, l) := congrArg (Set.rangeSplitting _) (Subtype.ext h)
  dsimp only
  rcases hs (q (f, k)) (f, k) (g, l) (hq _) h with e | e | e
  · rw [if_pos e, if_neg fun e' => hne (e.symm.trans (hq'.trans e')), hτ f k g l hne h, inv_inv,
      mul_one]
  · exact absurd e hne
  · rw [if_pos (hq'.symm.trans e), if_neg fun e' => hne (e'.symm.trans e), inv_one, one_mul]

end General

section Regular

variable {F E G : Type*} [Group G] {side : F → Fin 3 → E} (c : F → Fin 3 → G)

/-- The covering transformation of an element of the group multiplies the sheets by it from the
left. -/
def deck (h : G) : DerivedSurface side (ofGroup c) → DerivedSurface side (ofGroup c) :=
  IdealRealization.map (fun p => (p.1, h * p.2)) (fun _ _ => by simp [Prod.ext_iff])
    (fun e => (e.1, h * e.2)) fun _ _ => Prod.ext rfl (mul_assoc _ _ _)

theorem continuous_deck (h : G) : Continuous (deck (side := side) c h) :=
  continuous_map _ _ _ _

theorem deck_mul (g h : G) (w : DerivedSurface side (ofGroup c)) :
    deck c (g * h) w = deck c g (deck c h w) := by
  obtain ⟨p, x, rfl⟩ := exists_rep w
  exact congrArg (fun i => mk _ (p.1, i) x) (mul_assoc _ _ _)

/-- The covering of an ordinary voltage assignment is regular: the group acts simply transitively
on the fibres. -/
theorem proj_eq_proj_iff (hs : SideLeTwo side) (v w : DerivedSurface side (ofGroup c)) :
    proj side (ofGroup c) v = proj side (ofGroup c) w ↔ ∃! h : G, deck c h v = w := by
  obtain ⟨⟨f, i⟩, x, rfl⟩ := exists_rep v
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := (proj_eq_mk_iff hs).1 h.symm
    refine ⟨j * i⁻¹, congrArg (fun i => mk _ (f, i) x) (inv_mul_cancel_right j i), fun h hh => ?_⟩
    exact eq_mul_inv_of_mul_eq ((fibre_bijective hs _ f x).1 (Subtype.ext hh))
  · rintro ⟨h, rfl, -⟩
    rfl

theorem ofGroup_swap :
    ofGroup (fun (_ : Unit) _ => Equiv.swap (0 : Fin 3) 1) () 0 (Equiv.swap 1 2) =
      Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide

end Regular

section PuncturedDisc

/-- A triangle with two of its sides glued. -/
def side : Unit → Fin 3 → Fin 2 := fun _ => ![0, 0, 1]

/-- The voltage that raises the sheet by one when one crosses the glued sides. -/
def shift : Unit → Fin 3 → Equiv.Perm ℤ := fun _ => ![Equiv.addRight 1, 1, 1]

/-- The sides of the copy of the triangle in the sheet `0`. -/
theorem derivedSide_shift :
    derivedSide (fun _ : Unit => (![0, 0, 1] : Fin 3 → Fin 2))
      (fun _ => ![Equiv.addRight (1 : ℤ), 1, 1]) ((), 0) = ![(0, 1), (0, 0), (1, 0)] := by
  decide

theorem connectedSpace_shift : ConnectedSpace (DerivedSurface side shift) := by
  have hx : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) ∈ idealTriangle := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]
      norm_num
    · fin_cases i <;> norm_num
  have hy : (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ idealTriangle := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]
      norm_num
    · fin_cases i <;> norm_num
  have hxy (n : ℤ) : mk (derivedSide side shift) ((), n) ⟨_, hx⟩ =
      mk (derivedSide side shift) ((), n + 1) ⟨_, hy⟩ :=
    mk_eq_mk (f := ()) (g := ()) (k := 0) (l := 1) (x := ⟨_, hx⟩) (y := ⟨_, hy⟩) (by decide)
      rfl rfl rfl rfl rfl n
  have h := IsConnected.iUnion_of_chain
    (fun n : ℤ => isConnected_range (continuous_mk (derivedSide side shift) ((), n)))
    fun n => ⟨_, ⟨_, rfl⟩, ⟨_, (hxy n).symm⟩⟩
  refine connectedSpace_iff_univ.2 (Set.eq_univ_of_forall (fun z => ?_) ▸ h)
  obtain ⟨⟨_, n⟩, x, rfl⟩ := exists_rep z
  exact Set.mem_iUnion.2 ⟨n, x, rfl⟩

theorem not_connectedSpace_one :
    ¬ ConnectedSpace (DerivedSurface side (1 : Unit → Fin 3 → Equiv.Perm ℤ)) := by
  intro h
  have hc : Continuous (lift (side := derivedSide side (1 : Unit → Fin 3 → Equiv.Perm ℤ))
      (fun p _ => p.2) fun p q ⟨_, _, _, h, _⟩ => (congrArg Prod.snd h :)) :=
    continuous_lift _ fun _ => continuous_const
  have := h.toPreconnectedSpace.constant hc (x := mk _ ((), 0) centre) (y := mk _ ((), 1) centre)
  exact absurd this (by decide)

end PuncturedDisc

end Published2.Voltage.DerivedSurfaceSanity
