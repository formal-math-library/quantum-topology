/-
The Peter-Weyl evaluation of the weighted integral over the faces of a cut surface.
-/
import Canon.Lemmas.WittenVolume.Invariant
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Contract
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Expansion
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.IrrepFaceIntegral
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The weighted integral over faces as a sum over colourings

A further variable for each edge gives every side a conjugator of its own, so the integral of a
product of characters at the relations of the faces, weighted by the traces along the edges, is
computed face by face and then edge by edge.  Expanding a convolution square of an approximate
unit in characters, the weighted integrals tend to the sum over the colourings of the faces by
positive integers which differ by one along each edge.

## Main statements

* `ConjectureProofs.SymplecticVolume.integral_prod_irrepChar_faceVal`: one colouring.
* `ConjectureProofs.SymplecticVolume.exists_tendsto_integral_regionSum`: the limit.
-/

open Matrix MeasureTheory Filter Topology WittenVolume SU2Rep

noncomputable section

namespace ConjectureProofs.SymplecticVolume

attribute [local instance] isTopologicalGroup_su2 compactSpace_su2 secondCountableTopology_su2

/-- A finite product of absolutely convergent series is the series over the tuples. -/
theorem hasSum_prod_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ → ℝ}
    (ha : ∀ i, Summable fun j => |a i j|) :
    HasSum (fun f : ι → ℕ => ∏ i, a i (f i)) (∏ i, ∑' j, a i j) := by
  let box : ℕ → Finset (ι → ℕ) := fun N => Fintype.piFinset fun _ => Finset.range N
  have hbox : ∀ (b : ι → ℕ → ℝ) N,
      ∑ f ∈ box N, ∏ i, b i (f i) = ∏ i, ∑ j ∈ Finset.range N, b i j := fun b N =>
    (Finset.prod_univ_sum _ _).symm
  have hmono : Monotone box := fun N M h =>
    Fintype.piFinset_subset _ _ fun _ => Finset.range_subset_range.2 h
  have hmem : ∀ f : ι → ℕ, ∃ N, f ∈ box N := fun f =>
    ⟨Finset.univ.sup f + 1, Fintype.mem_piFinset.2 fun i =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))⟩
  have hsum : Summable fun f : ι → ℕ => ∏ i, a i (f i) := by
    refine Summable.of_abs (summable_of_sum_le (c := ∏ i, ∑' j, |a i j|) (fun f => abs_nonneg _)
      fun s => ?_)
    obtain ⟨N, hN⟩ : ∃ N, s ⊆ box N :=
      ((tendsto_atTop_finset_of_monotone hmono hmem).eventually (eventually_ge_atTop s)).exists
    refine (Finset.sum_le_sum_of_subset_of_nonneg hN fun f _ _ => abs_nonneg _).trans ?_
    simp only [Finset.abs_prod]
    rw [hbox (fun i j => |a i j|)]
    exact Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) fun i _ =>
      (ha i).sum_le_tsum _ fun j _ => abs_nonneg _
  have h := hsum.hasSum.comp (tendsto_atTop_finset_of_monotone hmono hmem)
  simp only [Function.comp_def, hbox] at h
  exact (tendsto_nhds_unique h (tendsto_finsetProd _ fun i _ =>
    (ha i).of_abs.hasSum.tendsto_sum_nat)) ▸ hsum.hasSum

section Colouring

variable {α κ ι : Type*} [Fintype α] [Fintype κ] [Fintype ι] {c u : κ → α}
  (hinj : Function.Injective (Sum.elim c u)) {F : ι → Face α κ} {order : List ι}
  (hnd : order.Nodup) (hmem : ∀ V, V ∈ order) (hwf : IsWellFormed c u (order.map F))
  {l rt : κ → ι} (hl : ∀ V i, (i, false) ∈ (F V).ends ↔ l i = V)
  (hr : ∀ V i, (i, true) ∈ (F V).ends ↔ rt i = V)

section Separated

/-- The separate conjugator of a side: its connecting letter, or the variable of its edge. -/
def sideLetter (u : κ → α) (e : κ) (b : Bool) : α ⊕ κ := bif b then .inl (u e) else .inr e

/-- The conjugators and handle letters of a face in the separated variables. -/
def localLetters (u : κ → α) (F : ι → Face α κ) (V : ι) : List (α ⊕ κ) :=
  (((F V).handles.map fun p => ((Sum.inl p.1 : α ⊕ κ), (Sum.inl p.2 : α ⊕ κ))).flatMap
    fun p => [p.1, p.2]) ++ (F V).sides.map fun s => sideLetter u s.1 s.2.1

omit [Fintype α] [Fintype κ] [Fintype ι] in
/-- The letters of a face in the separated variables. -/
theorem localLetters_eq (V : ι) :
    localLetters u F V = (F V).handleLetters.map Sum.inl ++
      (F V).ends.map fun p => sideLetter u p.1 p.2 := by
  simp [localLetters, Face.handleLetters, Face.ends, List.map_flatMap, List.flatMap_map,
    Function.comp_def]

omit [Fintype α] [Fintype κ] [Fintype ι] in
include hinj in
/-- The conjugator determines the end. -/
theorem sideLetter_injective : Function.Injective fun p : κ × Bool => sideLetter u p.1 p.2 := by
  rintro ⟨e, b⟩ ⟨e', b'⟩ h
  cases b <;> cases b' <;> simp [sideLetter, u_inj hinj] at h <;> simp [h]

omit [Fintype α] [Fintype κ] [Fintype ι] in
include hmem in
/-- The ends of a face are ends of the list. -/
theorem mem_ends_of_region {V : ι} {p : κ × Bool} (h : p ∈ (F V).ends) :
    p ∈ (order.map F).flatMap Face.ends :=
  mem_flatMap_ends (List.mem_map.2 ⟨V, hmem V, rfl⟩) h

omit [Fintype α] [Fintype κ] [Fintype ι] in
include hinj hmem hwf in
/-- The local letters of a face are distinct. -/
theorem nodup_localLetters (V : ι) : (localLetters u F V).Nodup := by
  have hmV : F V ∈ order.map F := List.mem_map.2 ⟨V, hmem V, rfl⟩
  rw [localLetters_eq, List.nodup_append']
  refine ⟨((List.nodup_flatMap.1 hwf.nodup_handles).1 _ hmV).map Sum.inl_injective,
    ((List.nodup_flatMap.1 hwf.nodup_ends).1 _ hmV).map (sideLetter_injective hinj), ?_⟩
  intro a ha hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨⟨e, b⟩, he, h⟩ := List.mem_map.1 hb
  cases b <;> simp [sideLetter] at h
  exact (hwf.edge_notMem e _ (mem_ends_of_region hmem he)).2
    (h ▸ List.mem_flatMap.2 ⟨_, hmV, hx⟩)

omit [Fintype α] [Fintype κ] [Fintype ι] in
include hinj hmem hwf in
/-- The faces have no local letter in common. -/
theorem eq_of_mem_localLetters {V W : ι} {a : α ⊕ κ} (hV : a ∈ localLetters u F V)
    (hW : a ∈ localLetters u F W) : V = W := by
  by_contra hne
  have hh := (List.nodup_flatMap.1 hwf.nodup_handles).2
  have he := (List.nodup_flatMap.1 hwf.nodup_ends).2
  rw [List.pairwise_map] at hh he
  have : Std.Symm (fun V W => Function.onFun List.Disjoint Face.handleLetters (F V) (F W)) :=
    ⟨fun _ _ hd _ h₁ h₂ => hd h₂ h₁⟩
  have : Std.Symm (fun V W => Function.onFun List.Disjoint Face.ends (F V) (F W)) :=
    ⟨fun _ _ hd _ h₁ h₂ => hd h₂ h₁⟩
  simp only [localLetters_eq, List.mem_append, List.mem_map] at hV hW
  have key : ∀ {V W : ι} {x : α} {p : κ × Bool}, x ∈ (F V).handleLetters → p ∈ (F W).ends →
      sideLetter u p.1 p.2 ≠ Sum.inl x := by
    rintro V W x ⟨e, b⟩ hx hp h
    cases b <;> simp [sideLetter] at h
    exact (hwf.edge_notMem e _ (mem_ends_of_region hmem hp)).2
      (h ▸ List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨V, hmem V, rfl⟩, hx⟩)
  rcases hV with ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases hW with ⟨y, hy, h⟩ | ⟨q, hq, h⟩
  · exact hh.forall (hmem V) (hmem W) hne hx (Sum.inl_injective h ▸ hy)
  · exact key hx hq h
  · exact key hy hp h.symm
  · exact he.forall (hmem V) (hmem W) hne hp (sideLetter_injective hinj h ▸ hq)

omit [Fintype α] [Fintype κ] [Fintype ι] in
include hinj hmem hwf hl in
/-- The loops of the edges are not local letters. -/
theorem inl_notMem_localLetters (e : κ) (V : ι) : Sum.inl (c e) ∉ localLetters u F V := by
  simp only [localLetters_eq, List.mem_append, List.mem_map, not_or, not_exists, not_and]
  refine ⟨fun x hx h => ?_, fun p _ h => ?_⟩
  · refine (hwf.edge_notMem e false (mem_ends_of_region hmem ((hl (l e) e).2 rfl))).1 ?_
    exact Sum.inl_injective h ▸ List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨V, hmem V, rfl⟩, hx⟩
  · obtain ⟨e', b⟩ := p
    cases b <;> simp [sideLetter] at h
    exact c_ne_u hinj e e' h.symm

/-- The relation of a face in the separated variables. -/
def sepVal (c u : κ → α) (F : ι → Face α κ) (y : α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ)) (V : ι) :
    (specialUnitaryGroup (Fin 2) ℂ) :=
  handlesVal y ((F V).handles.map fun p => ((Sum.inl p.1 : α ⊕ κ), (Sum.inl p.2 : α ⊕ κ))) *
    ((F V).sides.map fun s => y (sideLetter u s.1 s.2.1) *
      (bif s.2.2 then y (Sum.inl (c s.1)) else (y (Sum.inl (c s.1)))⁻¹) *
        (y (sideLetter u s.1 s.2.1))⁻¹).prod

/-- The substitution which undoes the separation. -/
def separate (c u : κ → α) (y : α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ)) (a : α) :
    (specialUnitaryGroup (Fin 2) ℂ) :=
  Function.extend c (fun e => y (Sum.inr e)) 1 a * y (Sum.inl a) *
    Function.extend (Sum.elim c u) (fun p => (y (Sum.inr (Sum.elim id id p)))⁻¹) 1 a

omit [Fintype α] [Fintype κ] [Fintype ι] in
include hinj hmem hwf hl hr in
/-- The relations of the faces after the substitution. -/
theorem faceVal_separate (y : α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ)) (V : ι) :
    faceVal c u (separate c u y) (F V) = sepVal c u F y V := by
  have hci : Function.Injective c := fun e e' h => (c_inj hinj).1 h
  have hhand : ∀ x ∈ (F V).handleLetters, separate c u y x = y (Sum.inl x) := by
    intro x hx
    have hxm : x ∈ (order.map F).flatMap Face.handleLetters :=
      List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨V, hmem V, rfl⟩, hx⟩
    have h1 : ¬∃ e, c e = x := fun ⟨e, he⟩ =>
      (hwf.edge_notMem e false (mem_ends_of_region hmem ((hl (l e) e).2 rfl))).1 (he ▸ hxm)
    have h2 : ¬∃ p, Sum.elim c u p = x := by
      rintro ⟨e | e, he⟩
      · exact h1 ⟨e, he⟩
      · simp only [Sum.elim_inr] at he
        exact (hwf.edge_notMem e true (mem_ends_of_region hmem ((hr (rt e) e).2 rfl))).2 (he ▸ hxm)
    simp [separate, Function.extend_apply' _ _ _ h1, Function.extend_apply' _ _ _ h2]
  have hc : ∀ e, separate c u y (c e) = y (Sum.inr e) * y (Sum.inl (c e)) * (y (Sum.inr e))⁻¹ := by
    intro e
    have := hinj.extend_apply (fun p => (y (Sum.inr (Sum.elim id id p)))⁻¹) 1 (Sum.inl e)
    simp only [Sum.elim_inl] at this
    simp [separate, hci.extend_apply, this]
  have hu : ∀ e, separate c u y (u e) = y (Sum.inl (u e)) * (y (Sum.inr e))⁻¹ := by
    intro e
    have := hinj.extend_apply (fun p => (y (Sum.inr (Sum.elim id id p)))⁻¹) 1 (Sum.inr e)
    simp only [Sum.elim_inr] at this
    have h1 : ¬∃ e', c e' = u e := fun ⟨e', he⟩ => c_ne_u hinj e' e he
    simp [separate, this, Function.extend_apply' _ _ _ h1]
  rw [faceVal, sepVal]
  congr 1
  · simp only [handlesVal, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    simp only [handleVal, Function.comp_apply]
    rw [hhand p.1 (List.mem_flatMap.2 ⟨p, hp, by simp⟩),
      hhand p.2 (List.mem_flatMap.2 ⟨p, hp, by simp⟩)]
  · rw [sidesVal]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    obtain ⟨e, b, d⟩ := s
    cases b <;> cases d <;> simp [sideVal, endVal, sideLetter, hc, hu, mul_assoc]

omit [Fintype α] [Fintype κ] [Fintype ι] in
/-- An extension by `1` of continuous functions is continuous. -/
theorem continuous_extend_one {β : Type*} (h : β → α)
    {q : β → (α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ)) → (specialUnitaryGroup (Fin 2) ℂ)}
    (hq : ∀ b, Continuous (q b)) (a : α) :
    Continuous fun y => Function.extend h (fun b => q b y) 1 a := by
  classical
  simp only [Function.extend_def]
  split_ifs with h'
  · exact hq _
  · exact continuous_const

omit [Fintype α] [Fintype κ] [Fintype ι] in
/-- The substitution is continuous. -/
theorem continuous_separate : Continuous (separate c u) :=
  continuous_pi fun a =>
    ((continuous_extend_one c (fun e => continuous_apply (Sum.inr e)) a).mul
      (continuous_apply (Sum.inl a))).mul
      (continuous_extend_one (Sum.elim c u) (q := fun p y => (y (Sum.inr (Sum.elim id id p)))⁻¹)
        (fun _ => (continuous_apply _).inv) a)

omit [Fintype ι] in
/-- The substitution preserves the uniform law. -/
theorem measurePreserving_separate [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 2) ℂ))
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    MeasurePreserving (separate c u) (Measure.pi fun _ : α ⊕ κ => μ) (Measure.pi fun _ => μ) := by
  classical
  let L : (α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ)) → α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ) :=
    fun y =>
    Sum.elim (Function.extend c (fun e => y (Sum.inr e)) 1) 1
  let R : (α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ)) → α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ) :=
    fun y =>
    Sum.elim (Function.extend (Sum.elim c u) (fun p => (y (Sum.inr (Sum.elim id id p)))⁻¹) 1) 1
  have hLc : Continuous L := continuous_pi fun a => by
    rcases a with a | e
    · exact continuous_extend_one c (fun e => continuous_apply (Sum.inr e)) a
    · exact continuous_const
  have hRc : Continuous R := continuous_pi fun a => by
    rcases a with a | e
    · exact continuous_extend_one (Sum.elim c u)
        (q := fun p y => (y (Sum.inr (Sum.elim id id p)))⁻¹) (fun _ => (continuous_apply _).inv) a
    · exact continuous_const
  have h := measurePreserving_translateOn μ (fun a : α ⊕ κ => a.isLeft = true) L R (fun _ => true)
    hLc hRc (fun x y h => by simp [L, fun e : κ => h (Sum.inr e) (by simp)])
    (fun x y h => by simp [R, fun e : κ => h (Sum.inr e) (by simp)])
  have h' := (measurePreserving_comp_injective μ (f := (Sum.inl : α → α ⊕ κ))
    Sum.inl_injective).comp h
  convert h' using 1
  funext y a
  simp [separate, translateOn, L, R]

end Separated

/-- The product of the characters at the loops along the sides of a face. -/
def sidesChar (c : κ → α) (F : ι → Face α κ) (f : ι → ℕ)
    (y : α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ)) (V : ι) : ℝ :=
  ((F V).sides.map fun s => irrepChar (f V) (y (Sum.inl (c s.1)))).prod

omit [Fintype α] [Fintype κ] [Fintype ι] in
/-- It is continuous. -/
theorem continuous_sidesChar (f : ι → ℕ) (V : ι) :
    Continuous fun y : α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ) => sidesChar c F f y V :=
  continuous_list_prod _ fun _ _ => (continuous_irrepChar _).comp (continuous_apply _)

omit [Fintype α] [Fintype κ] [Fintype ι] in
/-- The relation in the separated variables is continuous. -/
theorem continuous_sepVal (V : ι) :
    Continuous fun y : α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ) => sepVal c u F y V := by
  refine (continuous_handlesVal _).mul (continuous_list_prod _ fun s _ => ?_)
  refine ((continuous_apply _).mul ?_).mul (continuous_apply _).inv
  cases s.2.2 <;> simp only [cond_true, cond_false] <;> fun_prop

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 2) ℂ))
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (f : ι → ℕ)

omit [Fintype ι] in
include hinj hmem hwf hl in
/-- **Integration face by face.** -/
theorem integral_prod_irrepChar_sepVal {W : List ι} (hW : W.Nodup)
    {G : (α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ)) → ℝ} (hG : Continuous G)
    (hGi : ∀ V ∈ W, ∀ x y, (∀ a, a ∉ localLetters u F V → x a = y a) → G x = G y) :
    ∫ y, (W.map fun V => irrepChar (f V) (sepVal c u F y V)).prod * G y
        ∂Measure.pi (fun _ => μ) =
      (W.map fun V => ((f V : ℝ) + 1) ^
          (1 - 2 * ((F V).handles.length : ℤ) - (F V).sides.length)).prod *
        ∫ y, (W.map fun V => sidesChar c F f y V).prod * G y ∂Measure.pi (fun _ => μ) := by
  induction W generalizing G with
  | nil => simp
  | cons V W ih =>
    obtain ⟨hVW, hW⟩ := List.nodup_cons.1 hW
    have hcV := fun e => inl_notMem_localLetters hinj hmem hwf hl e V
    have hG' : Continuous fun y => (W.map fun U => irrepChar (f U) (sepVal c u F y U)).prod * G y :=
      (continuous_list_prod _ fun U _ =>
        (continuous_irrepChar _).comp (continuous_sepVal U)).mul hG
    have hGi' : ∀ x y : α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ),
        (∀ a, a ∉ localLetters u F V → x a = y a) →
        (W.map fun U => irrepChar (f U) (sepVal c u F x U)).prod * G x =
          (W.map fun U => irrepChar (f U) (sepVal c u F y U)).prod * G y := by
      intro x y hxy
      rw [hGi V List.mem_cons_self x y hxy]
      refine congrArg (fun t => List.prod t * G y) ?_
      refine List.map_congr_left fun U hU => congrArg (irrepChar (f U)) ?_
      have hne : U ≠ V := fun h => hVW (h ▸ hU)
      have hloc : ∀ a ∈ localLetters u F U, x a = y a := fun a ha =>
        hxy a fun ha' => hne (eq_of_mem_localLetters hinj hmem hwf ha ha')
      simp only [sepVal]
      congr 1
      · refine handlesVal_congr fun p hp => ⟨hloc _ ?_, hloc _ ?_⟩ <;>
          exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)
      · congr 1
        refine List.map_congr_left fun s hs => ?_
        rw [hxy _ (hcV s.1), hloc _ (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
    have hface := integral_irrepChar_face μ (f V) (c := fun e => Sum.inl (c e))
      (w := sideLetter u)
      (H := (F V).handles.map fun p : α × α => ((Sum.inl p.1 : α ⊕ κ), (Sum.inl p.2 : α ⊕ κ)))
      (L := (F V).sides) (nodup_localLetters hinj hmem hwf V) (fun s _ => hcV s.1) hG' hGi'
    rw [List.length_map] at hface
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [show (∫ y, irrepChar (f V) (sepVal c u F y V) *
        ((W.map fun U => irrepChar (f U) (sepVal c u F y U)).prod * G y) ∂Measure.pi fun _ => μ) =
        _ from hface]
    congr 1
    have hswap := ih hW (G := fun y => sidesChar c F f y V * G y)
      ((continuous_sidesChar f V).mul hG) fun U hU x y hxy => by
        rw [hGi U (List.mem_cons_of_mem _ hU) x y hxy]
        refine congrArg (fun t => List.prod t * G y) ?_
        refine List.map_congr_left fun s _ => ?_
        rw [hxy _ (inl_notMem_localLetters hinj hmem hwf hl s.1 U)]
    simp only [sidesChar] at hswap ⊢
    simp only [mul_left_comm (List.prod (List.map _ (F V).sides))]
    exact hswap

omit [Fintype α] [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
include hnd hmem hwf hl hr in
/-- The sides of all faces pair up along the edges. -/
theorem prod_sidesChar (y : α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ)) :
    (order.map fun V => sidesChar c F f y V).prod =
      ∏ e, irrepChar (f (l e)) (y (Sum.inl (c e))) * irrepChar (f (rt e)) (y (Sum.inl (c e))) := by
  classical
  have hset : ∀ V, (F V).ends.toFinset =
      Finset.univ.filter fun p : κ × Bool => (bif p.2 then rt p.1 else l p.1) = V := fun V => by
    ext ⟨e, b⟩
    cases b <;> simp [hl, hr]
  have hV : ∀ V, sidesChar c F f y V = ∏ p ∈ Finset.univ.filter (fun p : κ × Bool =>
      (bif p.2 then rt p.1 else l p.1) = V),
        irrepChar (f (bif p.2 then rt p.1 else l p.1)) (y (Sum.inl (c p.1))) := fun V => by
    have hn : (F V).ends.Nodup :=
      (List.nodup_flatMap.1 hwf.nodup_ends).1 _ (List.mem_map.2 ⟨V, hmem V, rfl⟩)
    rw [← hset, List.prod_toFinset _ hn, Face.ends, List.map_map, sidesChar]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have : (s.1, s.2.1) ∈ (F V).ends := List.mem_map.2 ⟨s, hs, rfl⟩
    have hown : (bif s.2.1 then rt s.1 else l s.1) = V := by
      obtain ⟨e, b, d⟩ := s
      cases b
      · exact (hl V e).1 this
      · exact (hr V e).1 this
    simp [hown]
  rw [← List.prod_toFinset _ hnd, Finset.eq_univ_of_forall fun V => List.mem_toFinset.2 (hmem V),
    Finset.prod_congr rfl fun V _ => hV V]
  refine (Finset.prod_fiberwise Finset.univ (fun p : κ × Bool => bif p.2 then rt p.1 else l p.1)
    fun p => irrepChar (f (bif p.2 then rt p.1 else l p.1)) (y (Sum.inl (c p.1)))).trans ?_
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun e _ => by rw [Fintype.prod_bool]; simp [mul_comm]

include hinj hnd hmem hwf hl hr in
/-- **The integral of one colouring**: the degrees to the Euler characteristics less one, if the
colours differ by one along each edge. -/
theorem integral_prod_irrepChar_faceVal :
    ∫ x, (order.map fun V => irrepChar (f V) (faceVal c u x (F V))).prod *
        ∏ e, (x (c e)).1.trace.re ∂Measure.pi (fun _ => μ) =
      (∏ V, ((f V : ℝ) + 1) ^ (1 - 2 * ((F V).handles.length : ℤ) - (F V).sides.length)) *
        if ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1 then 1 else 0 := by
  classical
  have hci : Function.Injective fun e => (Sum.inl (c e) : α ⊕ κ) := fun e e' h =>
    (c_inj hinj).1 (Sum.inl_injective h)
  have hP : Continuous fun x : α → (specialUnitaryGroup (Fin 2) ℂ) => ∏ e, (x (c e)).1.trace.re :=
    continuous_finsetProd _ fun e _ => by fun_prop
  have hval : Continuous fun x : α → (specialUnitaryGroup (Fin 2) ℂ) =>
      (order.map fun V => irrepChar (f V) (faceVal c u x (F V))).prod :=
    continuous_list_prod _ fun V _ => (continuous_irrepChar _).comp (continuous_faceVal (F V))
  have htr : ∀ (y : α ⊕ κ → (specialUnitaryGroup (Fin 2) ℂ)) e,
      (separate c u y (c e)).1.trace.re = (y (Sum.inl (c e))).1.trace.re := fun y e => by
    have h1 := hinj.extend_apply (fun p => (y (Sum.inr (Sum.elim id id p)))⁻¹) 1 (Sum.inl e)
    simp only [Sum.elim_inl] at h1
    have h2 : Function.Injective c := fun e e' h => (c_inj hinj).1 h
    rw [← irrepChar_one_left, ← irrepChar_one_left]
    simp [separate, h1, h2.extend_apply, irrepChar_conj]
  rw [← (measurePreserving_separate (c := c) (u := u) μ).map_eq,
    integral_map continuous_separate.aemeasurable (hval.fun_mul hP).aestronglyMeasurable]
  simp only [faceVal_separate hinj hmem hwf hl hr, htr]
  rw [integral_prod_irrepChar_sepVal hinj hmem hwf hl μ f hnd
    (G := fun y => ∏ e, (y (Sum.inl (c e))).1.trace.re)
    (continuous_finsetProd _ fun e _ => by fun_prop)
    fun V _ x y hxy => Finset.prod_congr rfl fun e _ => by
      rw [hxy _ (inl_notMem_localLetters hinj hmem hwf hl e V)]]
  congr 1
  · rw [← List.prod_toFinset _ hnd,
      Finset.eq_univ_of_forall fun V => List.mem_toFinset.2 (hmem V)]
  simp only [prod_sidesChar hnd hmem hwf hl hr, ← Finset.prod_mul_distrib]
  let φ : κ → (specialUnitaryGroup (Fin 2) ℂ) → ℝ := fun e z =>
    z.1.trace.re * irrepChar (f (l e)) z * irrepChar (f (rt e)) z
  calc ∫ y, ∏ e, irrepChar (f (l e)) (y (Sum.inl (c e))) *
        irrepChar (f (rt e)) (y (Sum.inl (c e))) * (y (Sum.inl (c e))).1.trace.re
          ∂Measure.pi (fun _ => μ)
      = ∫ y, ∏ e, φ e (y (Sum.inl (c e))) ∂Measure.pi (fun _ => μ) := by
        refine integral_congr_ae (.of_forall fun y => Finset.prod_congr rfl fun e _ => ?_)
        simp only [φ]
        ring
    _ = ∫ z, ∏ e, φ e (z e) ∂Measure.pi (fun _ : κ => μ) := by
        have hm := measurePreserving_comp_injective μ hci
        rw [← hm.map_eq, integral_map
          (f := fun z : κ → (specialUnitaryGroup (Fin 2) ℂ) => ∏ e, φ e (z e))
          hm.measurable.aemeasurable (Continuous.aestronglyMeasurable
            (continuous_finsetProd _ fun e _ => (by fun_prop : Continuous (φ e)).comp'
              (continuous_apply e)))]
    _ = ∏ e, ∫ z, φ e z ∂μ := integral_fintype_prod_eq_prod φ
    _ = _ := by
        simp only [φ, integral_trace_mul_irrepChar_mul_irrepChar]
        split_ifs with h
        · exact Finset.prod_eq_one fun e _ => if_pos (h e)
        · obtain ⟨e, he⟩ := not_forall.1 h
          exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

end Colouring

section Limit

variable {α : Type*} {κ ι : Type} [Fintype α] [Fintype κ] [Fintype ι] {c u : κ → α}
  (hinj : Function.Injective (Sum.elim c u)) {F : ι → Face α κ} {order : List ι}
  (hnd : order.Nodup) (hmem : ∀ V, V ∈ order) (hwf : IsWellFormed c u (order.map F))
  {l rt : κ → ι} (hl : ∀ V i, (i, false) ∈ (F V).ends ↔ l i = V)
  (hr : ∀ V i, (i, true) ∈ (F V).ends ↔ rt i = V)

omit [Fintype α] in
/-- The weights of the colourings are summable. -/
theorem summable_colourings
    (hconn : ∀ v w, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) v w)
    {nV : ι → ℤ} {g : ℕ} (hg : 2 ≤ g) (hsum : ∑ V, nV V = 2 - 2 * (g : ℤ)) :
    Summable fun f : {f : ι → ℕ // (∀ v, 1 ≤ f v) ∧ ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1} =>
      ∏ V, (f.1 V : ℝ) ^ nV V := by
  have hA : ∀ r : ℕ, -Complex.exp (Complex.I * Real.pi / (2 * r)) ≠ 0 := fun r =>
    neg_ne_zero.2 (Complex.exp_ne_zero _)
  have h := (tendsto_graphSum (b := fun _ => 0) (n := nV) hconn ⟨1 - (g : ℤ), by omega⟩ (by omega)
    (fun r => Units.mk0 _ (hA r)) fun r _ => rfl).1
  refine h.abs.congr fun f => ?_
  rw [Finset.abs_prod]
  exact Finset.prod_congr rfl fun V _ => by simp [abs_zpow, abs_mul]

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 2) ℂ))
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

include hinj hnd hmem hwf hl hr in
/-- **The weighted integrals over the faces of a cut surface** tend to the sum over the
colourings of its graph by positive integers. -/
theorem exists_tendsto_integral_regionSum
    (hconn : ∀ v w, Relation.EqvGen (fun p q => ∃ i, l i = p ∧ rt i = q) v w)
    {nV : ι → ℤ} (hn : ∀ V, nV V = 2 - 2 * ((F V).handles.length : ℤ) - (F V).sides.length)
    {g : ℕ} (hg : 2 ≤ g) (hsum : ∑ V, nV V = 2 - 2 * (g : ℤ)) :
    ∃ χ : ℕ → (specialUnitaryGroup (Fin 2) ℂ) → ℝ, IsApproxUnit atTop μ χ ∧
      (∀ n k z, χ n (k * z * k⁻¹) = χ n z) ∧
      Tendsto (fun n => ∫ x, ((order.map F).map fun V => χ n (faceVal c u x V)).prod *
          ∏ i, (x (c i)).1.trace.re ∂Measure.pi (fun _ => μ)) atTop
        (𝓝 (∑' f : {f : ι → ℕ // (∀ v, 1 ≤ f v) ∧ ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1},
          ∏ V, (f.1 V : ℝ) ^ nV V)) := by
  classical
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  obtain ⟨ψ, hψ, hψc⟩ := exists_centralApproxUnit μ
  refine ⟨fun n => convUnit μ (ψ n) (ψ n), isApproxUnit_convUnit μ hψ hψ,
    fun n => convUnit_conj μ (hψ.continuous n) (hψ.continuous n) (hψc n) (hψc n), ?_⟩
  set a : ℕ → ℕ → ℝ := fun n j => ∫ z, ψ n z * irrepChar j z ∂μ with hadef
  set J : (ι → ℕ) → ℝ := fun f =>
    (∏ V, ((f V : ℝ) + 1) ^ (1 - 2 * ((F V).handles.length : ℤ) - (F V).sides.length)) *
      if ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1 then 1 else 0 with hJ
  set P : (α → (specialUnitaryGroup (Fin 2) ℂ)) → ℝ := fun x => ∏ i, (x (c i)).1.trace.re
  have hP : Continuous P := continuous_finsetProd _ fun e _ => by fun_prop
  have hPle : ∀ x, |P x| ≤ 2 ^ Fintype.card κ := fun x => by
    simp only [P, Finset.abs_prod]
    exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun e _ => abs_re_trace_le _).trans_eq
      (by simp)
  have ha : ∀ n, Summable fun j => a n j ^ 2 := fun n =>
    summable_sq_integral_mul_irrepChar (hψ.continuous n)
  have hterm : ∀ n (f : ι → ℕ) (x : α → (specialUnitaryGroup (Fin 2) ℂ)),
      ∏ V, a n (f V) ^ 2 / ((f V : ℝ) + 1) * irrepChar (f V) (faceVal c u x (F V)) =
        (∏ V, a n (f V) ^ 2 / ((f V : ℝ) + 1)) *
          (order.map fun V => irrepChar (f V) (faceVal c u x (F V))).prod := fun n f x => by
    rw [← List.prod_toFinset _ hnd, Finset.eq_univ_of_forall fun V => List.mem_toFinset.2 (hmem V),
      Finset.prod_mul_distrib]
  -- the expansion
  have hswap : ∀ n, HasSum (fun f => (∏ V, a n (f V) ^ 2 / ((f V : ℝ) + 1)) * J f)
      (∫ x, ((order.map F).map fun V => convUnit μ (ψ n) (ψ n) (faceVal c u x V)).prod * P x
        ∂Measure.pi (fun _ => μ)) := fun n => by
    have hb := hasSum_prod_pi (ι := ι) (a := fun _ j => a n j ^ 2) fun _ => (ha n).abs
    have hpt : ∀ x : α → (specialUnitaryGroup (Fin 2) ℂ), HasSum (fun f : ι → ℕ =>
        (∏ V, a n (f V) ^ 2 / ((f V : ℝ) + 1) * irrepChar (f V) (faceVal c u x (F V))) * P x)
        (((order.map F).map fun V => convUnit μ (ψ n) (ψ n) (faceVal c u x V)).prod * P x) :=
      fun x => by
      have h := hasSum_prod_pi (ι := ι) (a := fun V j =>
        a n j ^ 2 / ((j : ℝ) + 1) * irrepChar j (faceVal c u x (F V))) fun V =>
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
            (fun j => abs_coeff_mul_irrepChar_le j _) (ha n)
      rw [Finset.prod_congr rfl fun V _ =>
        (hasSum_convUnit (hψ.continuous n) (hψc n) (faceVal c u x (F V))).tsum_eq] at h
      rw [List.map_map, ← List.prod_toFinset _ hnd,
        Finset.eq_univ_of_forall fun V => List.mem_toFinset.2 (hmem V)]
      exact h.mul_right _
    have h := hasSum_integral_of_dominated_convergence (μ := Measure.pi fun _ : α => μ)
      (fun f _ => (∏ V, a n (f V) ^ 2) * 2 ^ Fintype.card κ)
      (F := fun (f : ι → ℕ) x =>
        (∏ V, a n (f V) ^ 2 / ((f V : ℝ) + 1) * irrepChar (f V) (faceVal c u x (F V))) * P x)
      (fun f => ((continuous_finsetProd _ fun V _ => continuous_const.mul
        ((continuous_irrepChar _).comp (continuous_faceVal (F V)))).mul hP).aestronglyMeasurable)
      (fun f => .of_forall fun x => by
        rw [norm_mul, norm_prod]
        exact mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun V _ =>
          abs_coeff_mul_irrepChar_le (f V) _) (hPle x) (norm_nonneg _)
          (Finset.prod_nonneg fun V _ => sq_nonneg _))
      (.of_forall fun _ => hb.summable.mul_right _) (integrable_const _) (.of_forall hpt)
    refine h.congr_fun fun f => ?_
    simp only [hterm, mul_assoc, integral_const_mul]
    exact congrArg _ (integral_prod_irrepChar_faceVal hinj hnd hmem hwf hl hr μ f).symm
  -- the limit of one colouring
  set w : (ι → ℕ) → ℝ := fun f =>
    if ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1 then ∏ V, ((f V : ℝ) + 1) ^ nV V else 0 with hw
  have hJw : ∀ f : ι → ℕ, (∏ V, ((f V : ℝ) + 1)) * J f = w f := fun f => by
    simp only [hJ, hw]
    split_ifs
    · rw [mul_one, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun V _ => ?_
      rw [← zpow_one_add₀ (by positivity), hn]
      congr 1
      ring
    · simp
  have hle : ∀ n j, |a n j| ≤ (j : ℝ) + 1 := fun n j => by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ z, |ψ n z * irrepChar j z| ∂μ
        ≤ ∫ z, ψ n z * ((j : ℝ) + 1) ∂μ := by
          refine integral_mono (integrable_su2 ((hψ.continuous n).mul (continuous_irrepChar j)).abs)
            (integrable_su2 ((hψ.continuous n).mul continuous_const)) fun z => ?_
          simp only [abs_mul, abs_of_nonneg (hψ.nonneg n z)]
          exact mul_le_mul_of_nonneg_left (abs_irrepChar_le j z) (hψ.nonneg n z)
      _ = (j : ℝ) + 1 := by rw [integral_mul_const, hψ.integral_eq_one n, one_mul]
  -- the sum of the limits
  let i : {f : ι → ℕ // (∀ v, 1 ≤ f v) ∧ ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1} → ι → ℕ :=
    fun f V => f.1 V - 1
  have hi : Function.Injective i := fun f f' h => Subtype.ext (funext fun V => by
    have := congrFun h V
    have := f.2.1 V
    have := f'.2.1 V
    simp only [i] at *
    omega)
  have hiw : ∀ f, w (i f) = ∏ V, (f.1 V : ℝ) ^ nV V := fun f => by
    have hf : ∀ V, ((i f V : ℕ) : ℤ) = (f.1 V : ℤ) - 1 := fun V => by
      have := f.2.1 V
      simp only [i]
      omega
    simp only [hw, hf, sub_sub_sub_cancel_right, f.2.2, implies_true, if_true]
    refine Finset.prod_congr rfl fun V _ => ?_
    rw [show ((i f V : ℕ) : ℝ) + 1 = (f.1 V : ℝ) by
      rw [← Nat.cast_add_one]
      exact congrArg _ (Nat.sub_add_cancel (f.2.1 V))]
  have hrange : Function.support w ⊆ Set.range i := fun f hf => by
    have hf' : ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1 := by_contra fun h => hf (if_neg h)
    exact ⟨⟨fun V => f V + 1, fun V => Nat.le_add_left 1 _, fun e => by
      simpa using hf' e⟩, funext fun V => by simp [i]⟩
  have hwsum : Summable w := by
    rw [← hi.summable_iff fun f hf => by_contra fun h => hf (hrange h)]
    exact (summable_colourings hconn hg hsum).congr fun f => (hiw f).symm
  rw [← tsum_congr hiw, hi.tsum_eq hrange]
  refine Tendsto.congr (fun n => (hswap n).tsum_eq)
    (tendsto_tsum_of_dominated_convergence hwsum (fun f => ?_) (.of_forall fun n f => ?_))
  · rw [← hJw f]
    refine (tendsto_finsetProd _ fun V _ => ?_).mul_const _
    have h := ((hψ.tendsto_integral μ (continuous_irrepChar (f V))).pow 2).div_const
      ((f V : ℝ) + 1)
    rw [irrepChar_apply_one, sq ((f V : ℝ) + 1), mul_div_assoc,
      div_self (by positivity), mul_one] at h
    exact h
  · rw [← hJw f, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod,
      abs_of_nonneg (show 0 ≤ J f by simp only [hJ]; split_ifs <;> positivity)]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun V _ => ?_)
      (by simp only [hJ]; split_ifs <;> positivity)
    rw [abs_div, abs_sq, abs_of_pos (show (0 : ℝ) < (f V : ℝ) + 1 by positivity),
      div_le_iff₀ (by positivity), ← sq, sq_le_sq, abs_of_pos (show (0 : ℝ) < (f V : ℝ) + 1 by
        positivity)]
    exact hle n _

end Limit

end ConjectureProofs.SymplecticVolume
