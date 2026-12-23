/-
The listings of the simplices of a derived subdivision as flags.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Derived
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Relative

/-!
# Flags

In a derived subdivision a simplex of full dimension, listed by growing faces, is given by a
listing of a simplex of the old complex: its vertices in the order in which they join the faces.

## Main results

* `ShadowSignature.flag`: the listing given by a listing.
* `ShadowSignature.exists_flag_eq`: every sorted listing is one.
* `ShadowSignature.existsUnique_flag_map`: for a map that sends each centre into its face, each
  simplex has one listing whose flag maps onto it.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E}

/-- The dimension, cut off at four, of the face with a given centre. -/
def centreColour (K : SimplicialComplex ℝ E) (c : Finset E → E) (z : E) : Fin 5 :=
  ⟨min 4 ((Function.invFunOn c K.faces z).card - 1), by omega⟩

/-- The centres of the initial parts of a listing. -/
def flag (c : Finset E → E) {n : ℕ} (x : Fin (n + 1) → E) (i : Fin (n + 1)) : E :=
  c ((Finset.Iic i).image x)

omit [DecidableEq E] in
theorem centreColour_apply (hc : IsCentreMap K c) {r : Finset E} (hr : r ∈ K.faces) :
    (centreColour K c (c r) : ℕ) = min 4 (r.card - 1) := by
  show min 4 ((Function.invFunOn c K.faces (c r)).card - 1) = _
  rw [show Function.invFunOn c K.faces (c r) = r from hc.injOn.leftInvOn_invFunOn hr]

/-- The initial parts of a listing are faces. -/
theorem image_Iic_mem {n : ℕ} {x : Fin (n + 1) → E} (hx : K.IsOrderedFace x) (i : Fin (n + 1)) :
    (Finset.Iic i).image x ∈ K.faces :=
  K.down_closed hx.2 (Finset.image_subset_image (Finset.subset_univ _))
    (Finset.nonempty_Iic.image x)

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem card_image_Iic {n : ℕ} {x : Fin (n + 1) → E} (hx : Function.Injective x)
    (i : Fin (n + 1)) : ((Finset.Iic i).image x).card = i + 1 := by
  rw [Finset.card_image_of_injective _ hx, Fin.card_Iic]

/-- A flag lists a face of the derived subdivision. -/
theorem isOrderedFace_flag {hc : IsCentreMap K c} {n : ℕ} {x : Fin (n + 1) → E}
    (hx : K.IsOrderedFace x) : (derived K c hc).IsOrderedFace (flag c x) := by
  refine ⟨fun i j h => Fin.ext ?_, mem_derived.2 ⟨Finset.univ.image fun i =>
    (Finset.Iic i).image x, ⟨fun s hs => ?_, fun s hs t ht => ?_⟩,
    Finset.univ_nonempty.image _, ?_⟩⟩
  · have := congrArg Finset.card (hc.injOn (image_Iic_mem hx i) (image_Iic_mem hx j) h)
    rw [card_image_Iic hx.1, card_image_Iic hx.1] at this
    omega
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact image_Iic_mem hx i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    exact (le_total i j).imp (fun h => Finset.image_subset_image (Finset.Iic_subset_Iic.2 h))
      fun h => Finset.image_subset_image (Finset.Iic_subset_Iic.2 h)
  · rw [Finset.image_image]; rfl

/-- The colours of a flag grow by one at each step. -/
theorem centreColour_flag (hc : IsCentreMap K c) {x : Fin 5 → E} (hx : K.IsOrderedFace x)
    (i : Fin 5) : centreColour K c (flag c x i) = i :=
  Fin.ext (by rw [flag, centreColour_apply hc (image_Iic_mem hx i), card_image_Iic hx.1]; omega)

/-- Listings with one flag are equal. -/
theorem flag_injective (hc : IsCentreMap K c) {n : ℕ} {x y : Fin (n + 1) → E}
    (hx : K.IsOrderedFace x) (hy : K.IsOrderedFace y) (h : flag c x = flag c y) : x = y := by
  have e : ∀ i, (Finset.Iic i).image x = (Finset.Iic i).image y := fun i =>
    hc.injOn (image_Iic_mem hx i) (image_Iic_mem hy i) (congrFun h i)
  funext i
  induction i using WellFoundedLT.induction with | _ i ih => ?_
  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1
    (e i ▸ Finset.mem_image_of_mem x (Finset.mem_Iic.2 le_rfl) : x i ∈ (Finset.Iic i).image y)
  rcases (Finset.mem_Iic.1 hj).eq_or_lt with rfl | hlt
  · exact hjx.symm
  · exact absurd (hx.1 ((ih j hlt).trans hjx)) hlt.ne

/-- The colour is injective on the faces of the derived subdivision. -/
theorem injOn_centreColour {hc : IsCentreMap K c} (hdim : ∀ s ∈ K.faces, s.card ≤ 5)
    {a : Finset E} (ha : a ∈ (derived K c hc).faces) :
    InjOn (centreColour K c) a := by
  obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 ha
  intro u hu v hv huv
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  have h := congrArg Fin.val huv
  rw [centreColour_apply hc (hC.1 r hr), centreColour_apply hc (hC.1 t ht)] at h
  have := hdim r (hC.1 r hr)
  have := hdim t (hC.1 t ht)
  have := (K.nonempty_of_mem_faces (hC.1 r hr)).card_pos
  have := (K.nonempty_of_mem_faces (hC.1 t ht)).card_pos
  rcases hC.2 r hr t ht with h' | h'
  · rw [Finset.eq_of_subset_of_card_le h' (by omega)]
  · rw [Finset.eq_of_subset_of_card_le h' (by omega)]

/-- **Sorted listings are flags.** -/
theorem exists_flag_eq {hc : IsCentreMap K c} (hdim : ∀ s ∈ K.faces, s.card ≤ 5) {v : Fin 5 → E}
    (hv : (derived K c hc).IsOrderedFace v) (hvc : centreColour K c ∘ v = id) :
    ∃ x, K.IsOrderedFace x ∧ flag c x = v := by
  obtain ⟨C, hC, -, hCv⟩ := mem_derived.1 hv.2
  have hr : ∀ i, ∃ r ∈ C, c r = v i := fun i => Finset.mem_image.1 (hCv ▸ by simp)
  choose r hrC hrv using hr
  have hcard : ∀ i, (r i).card = i + 1 := fun i => by
    have h := congrArg Fin.val (congrFun hvc i)
    rw [Function.comp_apply, ← hrv, centreColour_apply hc (hC.1 _ (hrC i))] at h
    have := hdim _ (hC.1 _ (hrC i))
    have := (K.nonempty_of_mem_faces (hC.1 _ (hrC i))).card_pos
    simp only [id] at h
    omega
  have hmono : ∀ i j, i ≤ j → r i ⊆ r j := fun i j hij => by
    rcases hC.2 _ (hrC i) _ (hrC j) with h | h
    · exact h
    · have := Finset.card_le_card h
      rw [Finset.eq_of_subset_of_card_le h (by rw [hcard, hcard]; omega)]
  have hnew : ∀ i : Fin 5, ∃ y ∈ r i, ∀ j < i, y ∉ r j := fun i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces (hC.1 _ (hrC 0))
      exact ⟨y, hy, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
    · obtain ⟨y, hy, hy'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show (r j.castSucc).card < (r j.succ).card by rw [hcard, hcard]; simp)
      exact ⟨y, hy, fun k hk h => hy' (hmono k _ (Fin.le_castSucc_iff.2 hk) h)⟩
  choose x hx hxn using hnew
  have hinj : Function.Injective x := fun i j h => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hxn j i hlt (h ▸ hx i)
    · exact hxn i j hlt (h ▸ hx j)
  have himg : ∀ i, (Finset.Iic i).image x = r i := fun i =>
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun j hj => hmono j i (Finset.mem_Iic.1 hj) (hx j))
      (by rw [hcard, card_image_Iic hinj])
  have htop : Finset.univ.image x = r (Fin.last 4) := by
    rw [← himg]
    rfl
  exact ⟨x, ⟨hinj, htop ▸ hC.1 _ (hrC _)⟩, funext fun i => (congrArg c (himg i)).trans (hrv i)⟩

/-- For a map sending each centre into its face, each simplex has exactly one listing whose flag
is sent to it in order. -/
theorem existsUnique_flag_map {s : E → E} (hs : ∀ r ∈ K.faces, s (c r) ∈ r) :
    ∀ {n : ℕ} (t : Finset E), t ∈ K.faces → t.card = n + 1 →
      ∃! x : Fin (n + 1) → E, Finset.univ.image x = t ∧ s ∘ flag c x = x
  | 0, t, ht, hcard => by
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 hcard
    have h1 : ∀ x : Fin 1 → E, Finset.univ.image x = {y} → x = fun _ => y := fun x hx =>
      funext fun i => Finset.mem_singleton.1 (hx ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    refine ⟨fun _ => y, ⟨Finset.image_const Finset.univ_nonempty y, funext fun i => ?_⟩,
      fun x hx => h1 x hx.1⟩
    have e : (Finset.Iic i).image (fun _ : Fin 1 => y) = {y} :=
      Finset.image_const Finset.nonempty_Iic y
    simpa [flag, e] using hs _ ht
  | n + 1, t, ht, hcard => by
    have hy := hs t ht
    have ht' : t.erase (s (c t)) ∈ K.faces := K.down_closed ht (Finset.erase_subset _ _)
      (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hy]; omega))
    obtain ⟨x, ⟨hx, hxs⟩, huniq⟩ := existsUnique_flag_map hs (n := n) _ ht'
      (by rw [Finset.card_erase_of_mem hy]; omega)
    have hIic : ∀ (z : Fin (n + 2) → E) (i : Fin (n + 1)),
        (Finset.Iic i.castSucc).image z = (Finset.Iic i).image (Fin.init z) := fun z i => by
      rw [show (Fin.init z : Fin (n + 1) → E) = z ∘ Fin.castSucc from rfl, ← Finset.image_image,
        ← Fin.map_castSuccEmb_Iic, Finset.map_eq_image]
      rfl
    have huniv : ∀ z : Fin (n + 2) → E, (Finset.Iic (Fin.last (n + 1))).image z =
        Finset.univ.image z := fun z => by
      congr 1
      ext k
      simpa using Fin.le_last k
    have hsplit : ∀ z : Fin (n + 2) → E, Finset.univ.image z =
        insert (z (Fin.last (n + 1))) (Finset.univ.image (Fin.init z)) := fun z => by
      ext w; simp [Fin.exists_fin_succ', Fin.init, or_comm, eq_comm]
    refine ⟨Fin.snoc x (s (c t)), ⟨?_, funext fun i => ?_⟩, fun z hz => ?_⟩
    · rw [hsplit, Fin.snoc_last, Fin.init_snoc, hx, Finset.insert_erase hy]
    · induction i using Fin.lastCases with
      | last =>
        rw [Function.comp_apply, flag, huniv, hsplit, Fin.snoc_last, Fin.init_snoc, hx,
          Finset.insert_erase hy]
      | cast i =>
        rw [Function.comp_apply, flag, hIic, Fin.init_snoc, Fin.snoc_castSucc]
        exact congrFun hxs i
    · have hlast : z (Fin.last (n + 1)) = s (c t) := by
        have h := congrFun hz.2 (Fin.last (n + 1))
        rw [Function.comp_apply, flag, huniv, hz.1] at h
        exact h.symm
      have hzinj : Function.Injective z := fun a b h => by
        have hc' : (Finset.univ.image z).card = (Finset.univ : Finset (Fin (n + 2))).card := by
          rw [hz.1, hcard]; simp
        exact Finset.injOn_of_card_image_eq hc' (by simp) (by simp) h
      have hnot : s (c t) ∉ Finset.univ.image (Fin.init z) := fun h => by
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
        exact absurd (hzinj (hk.trans hlast.symm)) (Fin.castSucc_lt_last k).ne
      have hinit : Fin.init z = x := huniq _ ⟨by
        have e := (hsplit z).symm.trans hz.1
        rw [hlast] at e
        conv_rhs => arg 1; rw [← e]
        rw [Finset.erase_insert hnot], funext fun i => by
        rw [Function.comp_apply, flag, ← hIic]
        exact congrFun hz.2 i.castSucc⟩
      rw [← Fin.snoc_init_self z, hinit, hlast]

end ShadowSignature
