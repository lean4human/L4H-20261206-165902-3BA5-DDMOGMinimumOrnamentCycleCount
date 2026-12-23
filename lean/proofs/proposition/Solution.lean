import Target

-- Part 1: Infeasibility for s = 1 and L ≠ 4 (with 3 ≤ L)

private lemma s3ba5_weight_eq_sub {p L : ℕ} (e : DDMOGOrnamentCycles.Position p L ≃ Fin (p * L))
    (x : DDMOGOrnamentCycles.Position p L) :
    DDMOGOrnamentCycles.weight e x =
      ((e (DDMOGOrnamentCycles.predecessor x)).val : ℤ) -
      ((e (DDMOGOrnamentCycles.successor x)).val : ℤ) := by
  unfold DDMOGOrnamentCycles.weight DDMOGOrnamentCycles.label
  omega

private lemma s3ba5_pred_succ {p L : ℕ} (hL : 3 ≤ L) (x : DDMOGOrnamentCycles.Position p L) :
    DDMOGOrnamentCycles.successor (DDMOGOrnamentCycles.predecessor x) = x := by
  rcases x with ⟨c, j⟩
  ext
  · rfl
  · simp only [DDMOGOrnamentCycles.successor, DDMOGOrnamentCycles.predecessor]
    have hj := j.isLt
    by_cases h0 : j.val = 0
    · rw [h0]
      have h1 : (0 + L - 1) % L = L - 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : L - 1 + 1 = L := by omega
      rw [h2, Nat.mod_self]
    · have h1 : (j.val + L - 1) % L = j.val - 1 := by
        have : j.val + L - 1 = (j.val - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : j.val - 1 + 1 = j.val := by omega
      rw [h2, Nat.mod_eq_of_lt hj]

private lemma s3ba5_succ_pred {p L : ℕ} (hL : 3 ≤ L) (x : DDMOGOrnamentCycles.Position p L) :
    DDMOGOrnamentCycles.predecessor (DDMOGOrnamentCycles.successor x) = x := by
  rcases x with ⟨c, j⟩
  ext
  · rfl
  · simp only [DDMOGOrnamentCycles.successor, DDMOGOrnamentCycles.predecessor]
    have hj := j.isLt
    by_cases hlast : j.val + 1 = L
    · rw [hlast, Nat.mod_self]
      have h1 : (0 + L - 1) % L = L - 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1]; omega
    · have h1 : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : j.val + 1 + L - 1 = j.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma s3ba5_infeasible_s1_ne4 {L p : ℕ} (hL : 3 ≤ L) (hL4 : L ≠ 4) :
    ¬ DDMOGOrnamentCycles.Feasible L 1 p := by
  rintro ⟨_, _, hp, n, e, hcard, _⟩
  have hLpos : 0 < L := by omega
  let c0 : Fin p := ⟨0, hp⟩
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
  obtain ⟨j0, _, hj0_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin L)) (fun j => (e (c0, j)).val) hne
  let x0 : DDMOGOrnamentCycles.Position p L := (c0, j0)
  let u1 := DDMOGOrnamentCycles.predecessor x0
  let u2 := DDMOGOrnamentCycles.successor x0
  let y1 := DDMOGOrnamentCycles.predecessor u1
  let y2 := DDMOGOrnamentCycles.successor u2
  have hj0_lt := j0.isLt
  have hy1_val : y1.2.val = (j0.val + L - 2) % L := by
    change ((j0.val + L - 1) % L + L - 1) % L = (j0.val + L - 2) % L
    by_cases h0 : j0.val = 0
    · rw [h0]
      have h1 : (0 + L - 1) % L = L - 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : L - 1 + L - 1 = (L - 2) + L := by omega
      rw [h2, Nat.add_mod_right, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · by_cases h1 : j0.val = 1
      · rw [h1]
        have ha : (1 + L - 1) % L = 0 := by
          have : 1 + L - 1 = L := by omega
          rw [this, Nat.mod_self]
        rw [ha]
        have hb : (0 + L - 1) % L = L - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hc : (1 + L - 2) % L = L - 1 := by
          have : 1 + L - 2 = L - 1 := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        rw [hb, hc]
      · have ha : (j0.val + L - 1) % L = j0.val - 1 := by
          have : j0.val + L - 1 = (j0.val - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [ha]
        have hb : j0.val - 1 + L - 1 = (j0.val - 2) + L := by omega
        have hc : j0.val + L - 2 = (j0.val - 2) + L := by omega
        rw [hb, hc]
  have hy2_val : y2.2.val = (j0.val + 2) % L := by
    change ((j0.val + 1) % L + 1) % L = (j0.val + 2) % L
    rw [Nat.mod_add_mod]
  have hmod_sub2 : ∀ a : ℕ, a < L →
      (a + L - 2) % L = if a < 2 then a + L - 2 else a - 2 := by
    intro a ha
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt (by omega)
    · have : a + L - 2 = (a - 2) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hmod_add2 : ∀ a : ℕ, a < L →
      (a + 2) % L = if a + 2 < L then a + 2 else a + 2 - L := by
    intro a ha
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have h' : a + 2 = (a + 2 - L) + L := by omega
      conv_lhs => rw [h']
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hy1_ne_x0 : y1 ≠ x0 := by
    intro h
    have hv : y1.2.val = j0.val := congrArg (fun z => z.2.val) h
    rw [hy1_val, hmod_sub2 j0.val hj0_lt] at hv
    split_ifs at hv <;> omega
  have hy2_ne_x0 : y2 ≠ x0 := by
    intro h
    have hv : y2.2.val = j0.val := congrArg (fun z => z.2.val) h
    rw [hy2_val, hmod_add2 j0.val hj0_lt] at hv
    split_ifs at hv <;> omega
  have hy1_ne_y2 : y1 ≠ y2 := by
    intro h
    have hv : y1.2.val = y2.2.val := congrArg (fun z => z.2.val) h
    rw [hy1_val, hy2_val, hmod_sub2 j0.val hj0_lt, hmod_add2 j0.val hj0_lt] at hv
    split_ifs at hv <;> omega
  have he_y1_lt : (e y1).val < (e x0).val := by
    have hle : (e y1).val ≤ (e x0).val := hj0_max y1.2 (Finset.mem_univ _)
    have hne' : (e y1).val ≠ (e x0).val := fun h => hy1_ne_x0 (e.injective (Fin.ext h))
    omega
  have he_y2_lt : (e y2).val < (e x0).val := by
    have hle : (e y2).val ≤ (e x0).val := hj0_max y2.2 (Finset.mem_univ _)
    have hne' : (e y2).val ≠ (e x0).val := fun h => hy2_ne_x0 (e.injective (Fin.ext h))
    omega
  have hw1 : (DDMOGOrnamentCycles.weight e u1).natAbs = (e x0).val - (e y1).val := by
    rw [s3ba5_weight_eq_sub, s3ba5_pred_succ hL]
    change (((e y1).val : ℤ) - ((e x0).val : ℤ)).natAbs = (e x0).val - (e y1).val
    omega
  have hw2 : (DDMOGOrnamentCycles.weight e u2).natAbs = (e x0).val - (e y2).val := by
    rw [s3ba5_weight_eq_sub, s3ba5_succ_pred hL]
    change (((e x0).val : ℤ) - ((e y2).val : ℤ)).natAbs = (e x0).val - (e y2).val
    omega
  have hmem1 : (DDMOGOrnamentCycles.weight e u1).natAbs ∈ DDMOGOrnamentCycles.sites e := by
    rw [DDMOGOrnamentCycles.sites, Finset.mem_erase]
    exact ⟨by omega, Finset.mem_image_of_mem _ (Finset.mem_univ u1)⟩
  have hmem2 : (DDMOGOrnamentCycles.weight e u2).natAbs ∈ DDMOGOrnamentCycles.sites e := by
    rw [DDMOGOrnamentCycles.sites, Finset.mem_erase]
    exact ⟨by omega, Finset.mem_image_of_mem _ (Finset.mem_univ u2)⟩
  have hdiff : (DDMOGOrnamentCycles.weight e u1).natAbs ≠ (DDMOGOrnamentCycles.weight e u2).natAbs := by
    rw [hw1, hw2]
    intro h
    have hval : (e y1).val = (e y2).val := by omega
    exact hy1_ne_y2 (e.injective (Fin.ext hval))
  have hsub : {(DDMOGOrnamentCycles.weight e u1).natAbs,
      (DDMOGOrnamentCycles.weight e u2).natAbs} ⊆ DDMOGOrnamentCycles.sites e := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have h2 : 2 ≤ (DDMOGOrnamentCycles.sites e).card := by
    calc 2 = ({(DDMOGOrnamentCycles.weight e u1).natAbs,
          (DDMOGOrnamentCycles.weight e u2).natAbs} : Finset ℕ).card := by
            rw [Finset.card_pair hdiff]
      _ ≤ (DDMOGOrnamentCycles.sites e).card := Finset.card_le_card hsub
  omega

-- Part 2: 4-copy balanced construction

private lemma s3ba5_mul_add_lt {a b c d : ℕ} (ha : a < c) (hb : b < d) :
    a * d + b < c * d := by
  have h1 : a * d + d ≤ c * d := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right d ha
  omega

private def s3ba5_revFin {L : ℕ} (j : Fin L) : Fin L :=
  ⟨L - 1 - j.val, by omega⟩

private lemma s3ba5_revFin_invol {L : ℕ} (j : Fin L) :
    s3ba5_revFin (s3ba5_revFin j) = j := by
  ext; simp only [s3ba5_revFin]; omega

private lemma s3ba5_revFin_pred {L : ℕ} (hL : 3 ≤ L) (j : Fin L) :
    s3ba5_revFin ⟨(j.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ =
      ⟨((s3ba5_revFin j).val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
  ext
  simp only [s3ba5_revFin]
  have hj := j.isLt
  by_cases h0 : j.val = 0
  · rw [h0]
    have h1 : (0 + L - 1) % L = L - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : L - 1 - 0 + 1 = L := by omega
    rw [h2, Nat.mod_self]; omega
  · have h1 : (j.val + L - 1) % L = j.val - 1 := by
      have : j.val + L - 1 = (j.val - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : L - 1 - j.val + 1 < L := by omega
    rw [Nat.mod_eq_of_lt h2]; omega

private lemma s3ba5_revFin_succ {L : ℕ} (hL : 3 ≤ L) (j : Fin L) :
    s3ba5_revFin ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩ =
      ⟨((s3ba5_revFin j).val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ := by
  ext
  simp only [s3ba5_revFin]
  have hj := j.isLt
  by_cases hlast : j.val + 1 = L
  · rw [hlast, Nat.mod_self]
    have h1 : L - 1 - j.val = 0 := by omega
    rw [h1]
    have h2 : (0 + L - 1) % L = L - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h2]; omega
  · have h1 : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : (L - 1 - j.val + L - 1) % L = L - 2 - j.val := by
      have : L - 1 - j.val + L - 1 = (L - 2 - j.val) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h2]; omega

private def s3ba5_fourCopy {q L : ℕ} (hq : 0 < q) (hL : 3 ≤ L)
    (e : DDMOGOrnamentCycles.Position q L ≃ Fin (q * L)) :
    DDMOGOrnamentCycles.Position (4 * q) L ≃ Fin ((4 * q) * L) where
  toFun x :=
    let b := x.1.val / q
    let r : Fin q := ⟨x.1.val % q, Nat.mod_lt _ hq⟩
    let j' := if b = 1 ∨ b = 2 then s3ba5_revFin x.2 else x.2
    ⟨b * (q * L) + (e (r, j')).val, by
      have hx : x.1.val < q * 4 := by have := x.1.isLt; omega
      have hb : b < 4 := Nat.div_lt_of_lt_mul hx
      rw [Nat.mul_assoc]
      exact s3ba5_mul_add_lt hb (e (r, j')).isLt⟩
  invFun v :=
    have hD : 0 < q * L := Nat.mul_pos hq (by omega)
    let b := v.val / (q * L)
    let u : Fin (q * L) := ⟨v.val % (q * L), Nat.mod_lt _ hD⟩
    let p := e.symm u
    let j := if b = 1 ∨ b = 2 then s3ba5_revFin p.2 else p.2
    (⟨b * q + p.1.val, by
      have hv : v.val < (q * L) * 4 := by
        have h1 := v.isLt
        have h2 : (4 * q) * L = (q * L) * 4 := by rw [Nat.mul_assoc, Nat.mul_comm]
        omega
      have hb : b < 4 := Nat.div_lt_of_lt_mul hv
      exact s3ba5_mul_add_lt hb p.1.isLt⟩, j)
  left_inv x := by
    have hD : 0 < q * L := Nat.mul_pos hq (by omega)
    rcases x with ⟨c, j⟩
    dsimp only
    set b := c.val / q
    set r : Fin q := ⟨c.val % q, Nat.mod_lt _ hq⟩
    set j' := if b = 1 ∨ b = 2 then s3ba5_revFin j else j
    have he := (e (r, j')).isLt
    have hdiv : (b * (q * L) + (e (r, j')).val) / (q * L) = b := by
      rw [Nat.mul_comm b (q * L), Nat.mul_add_div hD, Nat.div_eq_of_lt he, add_zero]
    have hmod : (b * (q * L) + (e (r, j')).val) % (q * L) = (e (r, j')).val := by
      rw [Nat.mul_comm b (q * L), Nat.mul_add_mod, Nat.mod_eq_of_lt he]
    have hu : (⟨(b * (q * L) + (e (r, j')).val) % (q * L), Nat.mod_lt _ hD⟩ : Fin (q * L)) = e (r, j') :=
      Fin.ext hmod
    rw [hu, Equiv.symm_apply_apply]
    ext
    · dsimp only [b, r]
      rw [hdiv, Nat.mul_comm, Nat.div_add_mod]
    · dsimp only [j']
      rw [hdiv]
      split_ifs <;> simp [s3ba5_revFin_invol]
  right_inv v := by
    have hD : 0 < q * L := Nat.mul_pos hq (by omega)
    dsimp only
    set b := v.val / (q * L)
    set u : Fin (q * L) := ⟨v.val % (q * L), Nat.mod_lt _ hD⟩
    set p := e.symm u
    have hdiv : (b * q + p.1.val) / q = b := by
      rw [Nat.mul_comm b q, Nat.mul_add_div hq, Nat.div_eq_of_lt p.1.isLt, add_zero]
    have hmod : (b * q + p.1.val) % q = p.1.val := by
      rw [Nat.mul_comm b q, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.isLt]
    have hr : (⟨(b * q + p.1.val) % q, Nat.mod_lt _ hq⟩ : Fin q) = p.1 := Fin.ext hmod
    have hj : (if b = 1 ∨ b = 2 then s3ba5_revFin (if b = 1 ∨ b = 2 then s3ba5_revFin p.2 else p.2)
        else if b = 1 ∨ b = 2 then s3ba5_revFin p.2 else p.2) = p.2 := by
      split_ifs <;> simp [s3ba5_revFin_invol]
    ext
    dsimp only
    rw [hdiv, hr, hj]
    have hp : e (p.1, p.2) = u := e.apply_symm_apply u
    rw [hp]
    dsimp only [b, u]
    rw [Nat.mul_comm, Nat.div_add_mod]

private lemma s3ba5_fourCopy_weight {q L : ℕ} (hq : 0 < q) (hL : 3 ≤ L)
    (e : DDMOGOrnamentCycles.Position q L ≃ Fin (q * L))
    (c : Fin (4 * q)) (j : Fin L) :
    let b := c.val / q
    let r : Fin q := ⟨c.val % q, Nat.mod_lt _ hq⟩
    DDMOGOrnamentCycles.weight (s3ba5_fourCopy hq hL e) (c, j) =
      if b = 1 ∨ b = 2 then -(DDMOGOrnamentCycles.weight e (r, s3ba5_revFin j))
      else DDMOGOrnamentCycles.weight e (r, j) := by
  dsimp only
  rw [s3ba5_weight_eq_sub]
  simp only [s3ba5_fourCopy, Equiv.coe_fn_mk, DDMOGOrnamentCycles.predecessor,
    DDMOGOrnamentCycles.successor]
  split_ifs with h
  · rw [s3ba5_revFin_pred hL, s3ba5_revFin_succ hL, s3ba5_weight_eq_sub]
    simp only [DDMOGOrnamentCycles.predecessor, DDMOGOrnamentCycles.successor]
    omega
  · rw [s3ba5_weight_eq_sub]
    simp only [DDMOGOrnamentCycles.predecessor, DDMOGOrnamentCycles.successor]
    omega

private lemma s3ba5_fourCopy_sites {q L : ℕ} (hq : 0 < q) (hL : 3 ≤ L)
    (e : DDMOGOrnamentCycles.Position q L ≃ Fin (q * L)) :
    DDMOGOrnamentCycles.sites (s3ba5_fourCopy hq hL e) = DDMOGOrnamentCycles.sites e := by
  ext k
  simp only [DDMOGOrnamentCycles.sites, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hk0, ⟨⟨c, j⟩, hkj⟩⟩
    refine ⟨hk0, ?_⟩
    rw [s3ba5_fourCopy_weight hq hL e c j] at hkj
    split_ifs at hkj
    · refine ⟨(⟨c.val % q, Nat.mod_lt _ hq⟩, s3ba5_revFin j), ?_⟩
      simpa [Int.natAbs_neg] using hkj
    · exact ⟨(⟨c.val % q, Nat.mod_lt _ hq⟩, j), hkj⟩
  · rintro ⟨hk0, ⟨⟨r, j⟩, hkj⟩⟩
    refine ⟨hk0, ⟨(⟨r.val, by omega⟩, j), ?_⟩⟩
    rw [s3ba5_fourCopy_weight hq hL e ⟨r.val, by omega⟩ j]
    have hdiv : r.val / q = 0 := Nat.div_eq_of_lt r.isLt
    have hmod : r.val % q = r.val := Nat.mod_eq_of_lt r.isLt
    simp only [hdiv, hmod, Fin.eta]
    simpa using hkj

private def s3ba5_blockEquiv (q L : ℕ) (hq : 0 < q) :
    (Fin 4 × DDMOGOrnamentCycles.Position q L) ≃ DDMOGOrnamentCycles.Position (4 * q) L where
  toFun y :=
    let j := if y.1.val = 1 ∨ y.1.val = 2 then s3ba5_revFin y.2.2 else y.2.2
    (⟨y.1.val * q + y.2.1.val, s3ba5_mul_add_lt y.1.isLt y.2.1.isLt⟩, j)
  invFun x :=
    let b : Fin 4 := ⟨x.1.val / q, Nat.div_lt_of_lt_mul (by have := x.1.isLt; omega)⟩
    let r : Fin q := ⟨x.1.val % q, Nat.mod_lt _ hq⟩
    let j := if b.val = 1 ∨ b.val = 2 then s3ba5_revFin x.2 else x.2
    (b, (r, j))
  left_inv y := by
    rcases y with ⟨b, r, j⟩
    dsimp only
    have hdiv : (b.val * q + r.val) / q = b.val := by
      rw [Nat.mul_comm b.val q, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (b.val * q + r.val) % q = r.val := by
      rw [Nat.mul_comm b.val q, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    ext
    · exact hdiv
    · exact hmod
    · dsimp only
      have hj : (if (b.val * q + r.val) / q = 1 ∨ (b.val * q + r.val) / q = 2 then
          s3ba5_revFin (if b.val = 1 ∨ b.val = 2 then s3ba5_revFin j else j)
        else if b.val = 1 ∨ b.val = 2 then s3ba5_revFin j else j) = j := by
        rw [hdiv]; split_ifs <;> simp [s3ba5_revFin_invol]
      exact congrArg Fin.val hj
  right_inv x := by
    rcases x with ⟨c, j⟩
    dsimp only
    ext
    · dsimp only
      rw [Nat.mul_comm, Nat.div_add_mod]
    · dsimp only
      split_ifs <;> simp [s3ba5_revFin_invol]

private lemma s3ba5_sum_fin4 {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    match i with
    | ⟨0, _⟩ => left; rfl
    | ⟨1, _⟩ => right; left; rfl
    | ⟨2, _⟩ => right; right; left; rfl
    | ⟨3, _⟩ => right; right; right; rfl
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

private lemma s3ba5_fourCopy_balanced {q L : ℕ} (hq : 0 < q) (hL : 3 ≤ L)
    (e : DDMOGOrnamentCycles.Position q L ≃ Fin (q * L))
    (n : ℕ) (k : ℕ) :
    DDMOGOrnamentCycles.signedLabelSum n (s3ba5_fourCopy hq hL e) k =
      DDMOGOrnamentCycles.signedLabelSum n (s3ba5_fourCopy hq hL e) (-(k : ℤ)) := by
  have hsum : ∀ w : ℤ,
      DDMOGOrnamentCycles.signedLabelSum n (s3ba5_fourCopy hq hL e) w =
        (∑ x : DDMOGOrnamentCycles.Position q L,
          if DDMOGOrnamentCycles.weight e x = w then
            2 * (n : ℤ) + 3 * ((q * L : ℕ) : ℤ) + 2 * ((e x).val : ℤ) + 2
          else 0) +
        (∑ x : DDMOGOrnamentCycles.Position q L,
          if DDMOGOrnamentCycles.weight e x = -w then
            2 * (n : ℤ) + 3 * ((q * L : ℕ) : ℤ) + 2 * ((e x).val : ℤ) + 2
          else 0) := by
    intro w
    unfold DDMOGOrnamentCycles.signedLabelSum
    rw [Finset.sum_filter]
    rw [← Equiv.sum_comp (s3ba5_blockEquiv q L hq)]
    rw [Fintype.sum_prod_type]
    rw [s3ba5_sum_fin4]
    have h0 : ∀ x : DDMOGOrnamentCycles.Position q L,
        (if DDMOGOrnamentCycles.weight (s3ba5_fourCopy hq hL e) (s3ba5_blockEquiv q L hq (0, x)) = w
          then DDMOGOrnamentCycles.label n (s3ba5_fourCopy hq hL e) (s3ba5_blockEquiv q L hq (0, x))
          else 0) =
        if DDMOGOrnamentCycles.weight e x = w then (n : ℤ) + ((e x).val : ℤ) + 1 else 0 := by
      intro x
      rcases x with ⟨r, j⟩
      have hw := s3ba5_fourCopy_weight hq hL e ⟨0 * q + r.val, by omega⟩ j
      simp only [s3ba5_blockEquiv, Equiv.coe_fn_mk, Fin.val_zero]
      have h0f : ¬ (0 = 1 ∨ 0 = 2) := by omega
      simp only [h0f, ↓reduceIte]
      rw [hw]
      simp only [zero_mul, zero_add, Nat.div_eq_of_lt r.isLt, Nat.mod_eq_of_lt r.isLt,
        h0f, ↓reduceIte, Fin.eta, s3ba5_fourCopy, DDMOGOrnamentCycles.label, Equiv.coe_fn_mk,
        Nat.cast_add]
    have h1 : ∀ x : DDMOGOrnamentCycles.Position q L,
        (if DDMOGOrnamentCycles.weight (s3ba5_fourCopy hq hL e) (s3ba5_blockEquiv q L hq (1, x)) = w
          then DDMOGOrnamentCycles.label n (s3ba5_fourCopy hq hL e) (s3ba5_blockEquiv q L hq (1, x))
          else 0) =
        if DDMOGOrnamentCycles.weight e x = -w then
          (n : ℤ) + ((q * L : ℕ) : ℤ) + ((e x).val : ℤ) + 1
        else 0 := by
      intro x
      rcases x with ⟨r, j⟩
      have hdiv : (1 * q + r.val) / q = 1 := by
        rw [one_mul, Nat.add_div_left _ hq, Nat.div_eq_of_lt r.isLt]
      have hmod : (1 * q + r.val) % q = r.val := by
        rw [one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
      have hdiv' : (q + r.val) / q = 1 := by simpa [one_mul] using hdiv
      have hmod' : (q + r.val) % q = r.val := by simpa [one_mul] using hmod
      have hw := s3ba5_fourCopy_weight hq hL e ⟨1 * q + r.val, by omega⟩ (s3ba5_revFin j)
      simp only [s3ba5_blockEquiv, Equiv.coe_fn_mk, Fin.val_one, true_or, ↓reduceIte]
      rw [hw]
      simp only [hdiv, hmod, true_or, ↓reduceIte, s3ba5_revFin_invol, Fin.eta]
      have heq : (-DDMOGOrnamentCycles.weight e (r, j) = w) ↔ (DDMOGOrnamentCycles.weight e (r, j) = -w) := by
        omega
      simp only [heq, s3ba5_fourCopy, DDMOGOrnamentCycles.label, Equiv.coe_fn_mk,
        hdiv, hmod, hdiv', hmod', true_or, ↓reduceIte, s3ba5_revFin_invol, Fin.eta, one_mul,
        Nat.cast_add]
      split_ifs <;> omega
    have h2 : ∀ x : DDMOGOrnamentCycles.Position q L,
        (if DDMOGOrnamentCycles.weight (s3ba5_fourCopy hq hL e) (s3ba5_blockEquiv q L hq (2, x)) = w
          then DDMOGOrnamentCycles.label n (s3ba5_fourCopy hq hL e) (s3ba5_blockEquiv q L hq (2, x))
          else 0) =
        if DDMOGOrnamentCycles.weight e x = -w then
          (n : ℤ) + 2 * ((q * L : ℕ) : ℤ) + ((e x).val : ℤ) + 1
        else 0 := by
      intro x
      rcases x with ⟨r, j⟩
      have hdiv : (2 * q + r.val) / q = 2 := by
        rw [Nat.mul_comm 2 q, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (2 * q + r.val) % q = r.val := by
        rw [Nat.mul_comm 2 q, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hw := s3ba5_fourCopy_weight hq hL e ⟨2 * q + r.val, by omega⟩ (s3ba5_revFin j)
      simp only [s3ba5_blockEquiv, Equiv.coe_fn_mk, Fin.val_two, or_true, ↓reduceIte]
      rw [hw]
      simp only [hdiv, hmod, or_true, ↓reduceIte, s3ba5_revFin_invol, Fin.eta]
      have heq : (-DDMOGOrnamentCycles.weight e (r, j) = w) ↔ (DDMOGOrnamentCycles.weight e (r, j) = -w) := by
        omega
      simp only [heq, s3ba5_fourCopy, DDMOGOrnamentCycles.label, Equiv.coe_fn_mk,
        hdiv, hmod, or_true, ↓reduceIte, s3ba5_revFin_invol, Fin.eta, Nat.cast_add, Nat.cast_mul]
      split_ifs <;> omega
    have h3 : ∀ x : DDMOGOrnamentCycles.Position q L,
        (if DDMOGOrnamentCycles.weight (s3ba5_fourCopy hq hL e) (s3ba5_blockEquiv q L hq (3, x)) = w
          then DDMOGOrnamentCycles.label n (s3ba5_fourCopy hq hL e) (s3ba5_blockEquiv q L hq (3, x))
          else 0) =
        if DDMOGOrnamentCycles.weight e x = w then
          (n : ℤ) + 3 * ((q * L : ℕ) : ℤ) + ((e x).val : ℤ) + 1
        else 0 := by
      intro x
      rcases x with ⟨r, j⟩
      have hdiv : (3 * q + r.val) / q = 3 := by
        rw [Nat.mul_comm 3 q, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (3 * q + r.val) % q = r.val := by
        rw [Nat.mul_comm 3 q, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hw := s3ba5_fourCopy_weight hq hL e ⟨3 * q + r.val, by omega⟩ j
      have h3v : (3 : Fin 4).val = 3 := rfl
      simp only [s3ba5_blockEquiv, Equiv.coe_fn_mk, h3v]
      have h3f : ¬ (3 = 1 ∨ 3 = 2) := by omega
      simp only [h3f, ↓reduceIte]
      rw [hw]
      simp only [hdiv, hmod, h3f, ↓reduceIte, Fin.eta, s3ba5_fourCopy,
        DDMOGOrnamentCycles.label, Equiv.coe_fn_mk, Nat.cast_add, Nat.cast_mul]
      split_ifs <;> omega
    simp_rw [h0, h1, h2, h3]
    have h03 :
        (∑ x : DDMOGOrnamentCycles.Position q L,
          if DDMOGOrnamentCycles.weight e x = w then (n : ℤ) + ((e x).val : ℤ) + 1 else 0) +
        (∑ x : DDMOGOrnamentCycles.Position q L,
          if DDMOGOrnamentCycles.weight e x = w then
            (n : ℤ) + 3 * ((q * L : ℕ) : ℤ) + ((e x).val : ℤ) + 1
          else 0) =
        ∑ x : DDMOGOrnamentCycles.Position q L,
          if DDMOGOrnamentCycles.weight e x = w then
            2 * (n : ℤ) + 3 * ((q * L : ℕ) : ℤ) + 2 * ((e x).val : ℤ) + 2
          else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> omega
    have h12 :
        (∑ x : DDMOGOrnamentCycles.Position q L,
          if DDMOGOrnamentCycles.weight e x = -w then
            (n : ℤ) + ((q * L : ℕ) : ℤ) + ((e x).val : ℤ) + 1
          else 0) +
        (∑ x : DDMOGOrnamentCycles.Position q L,
          if DDMOGOrnamentCycles.weight e x = -w then
            (n : ℤ) + 2 * ((q * L : ℕ) : ℤ) + ((e x).val : ℤ) + 1
          else 0) =
        ∑ x : DDMOGOrnamentCycles.Position q L,
          if DDMOGOrnamentCycles.weight e x = -w then
            2 * (n : ℤ) + 3 * ((q * L : ℕ) : ℤ) + 2 * ((e x).val : ℤ) + 2
          else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> omega
    omega
  rw [hsum k, hsum (-(k : ℤ)), neg_neg, add_comm]

private lemma s3ba5_feasible_of_sites {L s q : ℕ} (hL : 3 ≤ L) (hs : 0 < s) (hq : 0 < q)
    (e : DDMOGOrnamentCycles.Position q L ≃ Fin (q * L))
    (hcard : (DDMOGOrnamentCycles.sites e).card = s) :
    DDMOGOrnamentCycles.Feasible L s (4 * q) := by
  refine ⟨hL, hs, by omega, 4 * q * L, s3ba5_fourCopy hq hL e, ?_, ?_⟩
  · rw [s3ba5_fourCopy_sites hq hL e, hcard]
  · intro k hk
    refine ⟨?_, s3ba5_fourCopy_balanced hq hL e (4 * q * L) k⟩
    rw [DDMOGOrnamentCycles.sites, Finset.mem_erase, Finset.mem_image] at hk
    rcases hk with ⟨_, x, _, rfl⟩
    rw [s3ba5_weight_eq_sub]
    have h1 := ((s3ba5_fourCopy hq hL e) (DDMOGOrnamentCycles.predecessor x)).isLt
    have h2 := ((s3ba5_fourCopy hq hL e) (DDMOGOrnamentCycles.successor x)).isLt
    omega

-- Part 3: Arithmetic-progression block construction

private def s3ba5_blockCons {d q L : ℕ} (hd : 0 < d) (hL : 3 ≤ L)
    (eRest : DDMOGOrnamentCycles.Position q L ≃ Fin (q * L)) :
    DDMOGOrnamentCycles.Position (d + q) L ≃ Fin ((d + q) * L) where
  toFun x :=
    if h : x.1.val < d then
      ⟨x.2.val * d + x.1.val, by
        have h1 : x.2.val * d + x.1.val < L * d := s3ba5_mul_add_lt x.2.isLt h
        have h2 : L * d ≤ (d + q) * L := by
          rw [Nat.mul_comm L d]; exact Nat.mul_le_mul_right L (Nat.le_add_right d q)
        exact lt_of_lt_of_le h1 h2⟩
    else
      let r : Fin q := ⟨x.1.val - d, by have hx := x.1.isLt; omega⟩
      ⟨d * L + (eRest (r, x.2)).val, by
        have he := (eRest (r, x.2)).isLt
        rw [Nat.add_mul]; omega⟩
  invFun v :=
    if h : v.val < d * L then
      (⟨v.val % d, by have := Nat.mod_lt v.val hd; omega⟩,
       ⟨v.val / d, Nat.div_lt_of_lt_mul h⟩)
    else
      let u : Fin (q * L) := ⟨v.val - d * L, by have hv : v.val < d * L + q * L := (by rw [← Nat.add_mul]; exact v.isLt); omega⟩
      let p := eRest.symm u
      (⟨d + p.1.val, by have := p.1.isLt; omega⟩, p.2)
  left_inv x := by
    rcases x with ⟨c, j⟩
    dsimp only
    split_ifs with h1 h2 h2
    · ext
      · dsimp only
        rw [Nat.mul_comm j.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      · dsimp only
        rw [Nat.mul_comm j.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt h1, add_zero]
    · exfalso; apply h2
      have hlt : j.val * d + c.val < L * d := s3ba5_mul_add_lt j.isLt h1
      rwa [Nat.mul_comm L d] at hlt
    · exfalso; dsimp only at h2; omega
    · have hcr : c.val - d < q := by have hc := c.isLt; omega
      have hu : (⟨d * L + (eRest (⟨c.val - d, hcr⟩, j)).val - d * L,
          by have he := (eRest (⟨c.val - d, hcr⟩, j)).isLt; omega⟩ : Fin (q * L)) =
          eRest (⟨c.val - d, hcr⟩, j) := by ext; simp
      ext
      · dsimp only; rw [hu, Equiv.symm_apply_apply]; dsimp only; omega
      · dsimp only; rw [hu, Equiv.symm_apply_apply]
  right_inv v := by
    dsimp only
    split_ifs with h1 h2 h2
    · ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]
    · exfalso; exact h2 (Nat.mod_lt _ hd)
    · exfalso; dsimp only at h2; omega
    · ext; dsimp only
      set u : Fin (q * L) := ⟨v.val - d * L, by have hv : v.val < d * L + q * L := (by rw [← Nat.add_mul]; exact v.isLt); omega⟩
      have hr : (⟨d + (eRest.symm u).1.val - d, by have := (eRest.symm u).1.isLt; omega⟩ : Fin q) =
          (eRest.symm u).1 := by ext; simp
      rw [hr, Prod.mk.eta, Equiv.apply_symm_apply]
      dsimp only [u]; omega

private def s3ba5_blocks (L : ℕ) (hL : 3 ≤ L) :
    (steps : List ℕ) → (∀ d ∈ steps, 0 < d) →
      DDMOGOrnamentCycles.Position steps.sum L ≃ Fin (steps.sum * L)
  | [], _ =>
    { toFun := fun x => Fin.elim0 x.1
      invFun := fun v => Fin.elim0 (Fin.cast (by simp) v)
      left_inv := fun x => Fin.elim0 x.1
      right_inv := fun v => Fin.elim0 (Fin.cast (by simp) v) }
  | d :: rest, hpos =>
    s3ba5_blockCons (hpos d (by simp)) hL (s3ba5_blocks L hL rest (fun r hr => hpos r (by simp [hr])))

private lemma s3ba5_blockCons_sites {d q L : ℕ} (hd : 0 < d) (hL : 3 ≤ L)
    (eRest : DDMOGOrnamentCycles.Position q L ≃ Fin (q * L)) :
    DDMOGOrnamentCycles.sites (s3ba5_blockCons hd hL eRest) =
      {2 * d, (L - 2) * d} ∪ DDMOGOrnamentCycles.sites eRest := by
  let e := s3ba5_blockCons hd hL eRest
  have hstep_wt : ∀ (c : Fin (d + q)) (j : Fin L),
      c.val < d →
      (DDMOGOrnamentCycles.weight e (c, j)).natAbs = 2 * d ∨
      (DDMOGOrnamentCycles.weight e (c, j)).natAbs = (L - 2) * d := by
    intro c j hc
    rw [s3ba5_weight_eq_sub]
    simp only [e, s3ba5_blockCons, Equiv.coe_fn_mk, DDMOGOrnamentCycles.predecessor,
      DDMOGOrnamentCycles.successor, hc, ↓reduceDIte]
    have hj := j.isLt
    by_cases h0 : j.val = 0
    · right
      rw [h0]
      have hp : (0 + L - 1) % L = L - 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hs : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hp, hs]
      have hnat : (L - 1) * d = (L - 2) * d + 1 * d := by
        rw [← Nat.add_mul]; congr 1; omega
      have : (((L - 1) * d + c.val : ℕ) : ℤ) - (((1 * d + c.val : ℕ) : ℤ)) = ((L - 2) * d : ℕ) := by
        omega
      rw [this, Int.natAbs_natCast]
    · by_cases hlast : j.val + 1 = L
      · right
        have hp : (j.val + L - 1) % L = L - 2 := by
          have : j.val + L - 1 = (L - 2) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hs : (j.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
        rw [hp, hs]
        have : (((L - 2) * d + c.val : ℕ) : ℤ) - (((0 * d + c.val : ℕ) : ℤ)) = ((L - 2) * d : ℕ) := by
          simp
        rw [this, Int.natAbs_natCast]
      · left
        have hp : (j.val + L - 1) % L = j.val - 1 := by
          have : j.val + L - 1 = (j.val - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hs : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hp, hs]
        have hnat : (j.val + 1) * d = (j.val - 1) * d + 2 * d := by
          rw [← Nat.add_mul]; congr 1; omega
        have : (((j.val - 1) * d + c.val : ℕ) : ℤ) - (((j.val + 1) * d + c.val : ℕ) : ℤ) =
            -((2 * d : ℕ) : ℤ) := by
          omega
        rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  have hrest_wt : ∀ (c : Fin (d + q)) (j : Fin L) (hc : ¬ c.val < d),
      DDMOGOrnamentCycles.weight e (c, j) =
        DDMOGOrnamentCycles.weight eRest (⟨c.val - d, by have := c.isLt; omega⟩, j) := by
    intro c j hc
    rw [s3ba5_weight_eq_sub, s3ba5_weight_eq_sub]
    simp only [e, s3ba5_blockCons, Equiv.coe_fn_mk, DDMOGOrnamentCycles.predecessor,
      DDMOGOrnamentCycles.successor, hc, ↓reduceDIte]
    omega
  ext k
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hk
    rw [DDMOGOrnamentCycles.sites, Finset.mem_erase, Finset.mem_image] at hk
    rcases hk with ⟨hk0, ⟨⟨c, j⟩, _, rfl⟩⟩
    by_cases hc : c.val < d
    · left; exact hstep_wt c j hc
    · right
      rw [hrest_wt c j hc, DDMOGOrnamentCycles.sites, Finset.mem_erase]
      exact ⟨by rw [← hrest_wt c j hc]; exact hk0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro hk
    rcases hk with (rfl | rfl) | hk
    · have hval : (DDMOGOrnamentCycles.weight e (⟨0, by omega⟩, ⟨1, by omega⟩)).natAbs = 2 * d := by
        rw [s3ba5_weight_eq_sub]
        simp only [e, s3ba5_blockCons, Equiv.coe_fn_mk, DDMOGOrnamentCycles.predecessor,
          DDMOGOrnamentCycles.successor, hd, ↓reduceDIte]
        have hp : (1 + L - 1) % L = 0 := by
          have : 1 + L - 1 = L := by omega
          rw [this, Nat.mod_self]
        have hs : (1 + 1) % L = 2 := Nat.mod_eq_of_lt (by omega)
        rw [hp, hs]
        have : ((0 * d + 0 : ℕ) : ℤ) - ((2 * d + 0 : ℕ) : ℤ) = -((2 * d : ℕ) : ℤ) := by omega
        rw [this, Int.natAbs_neg, Int.natAbs_natCast]
      rw [← hval, DDMOGOrnamentCycles.sites, Finset.mem_erase]
      exact ⟨by rw [hval]; omega, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · have hval : (DDMOGOrnamentCycles.weight e (⟨0, by omega⟩, ⟨0, by omega⟩)).natAbs = (L - 2) * d := by
        rw [s3ba5_weight_eq_sub]
        simp only [e, s3ba5_blockCons, Equiv.coe_fn_mk, DDMOGOrnamentCycles.predecessor,
          DDMOGOrnamentCycles.successor, hd, ↓reduceDIte]
        have hp : (0 + L - 1) % L = L - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hs : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hp, hs]
        have hnat : (L - 1) * d = (L - 2) * d + 1 * d := by
          rw [← Nat.add_mul]; congr 1; omega
        have : (((L - 1) * d + 0 : ℕ) : ℤ) - ((1 * d + 0 : ℕ) : ℤ) = (((L - 2) * d : ℕ) : ℤ) := by
          omega
        rw [this, Int.natAbs_natCast]
      rw [← hval, DDMOGOrnamentCycles.sites, Finset.mem_erase]
      exact ⟨by rw [hval]; exact Nat.ne_of_gt (Nat.mul_pos (by omega) hd),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · rw [DDMOGOrnamentCycles.sites, Finset.mem_erase, Finset.mem_image] at hk
      rcases hk with ⟨hk0, ⟨c', j⟩, _, hkj⟩
      let c : Fin (d + q) := ⟨d + c'.val, by have := c'.isLt; omega⟩
      have hc : ¬ c.val < d := by dsimp [c]; omega
      have hw := hrest_wt c j hc
      have hc' : (⟨c.val - d, by have := c.isLt; omega⟩ : Fin q) = c' := by
        ext; dsimp [c]; omega
      rw [hc'] at hw
      rw [DDMOGOrnamentCycles.sites, Finset.mem_erase]
      exact ⟨hk0, Finset.mem_image.mpr ⟨(c, j), Finset.mem_univ _, by rw [hw, hkj]⟩⟩

private lemma s3ba5_blocks_sites (L : ℕ) (hL : 3 ≤ L) :
    ∀ (steps : List ℕ) (hpos : ∀ d ∈ steps, 0 < d),
      DDMOGOrnamentCycles.sites (s3ba5_blocks L hL steps hpos) =
        (steps.toFinset.image (2 * ·)) ∪ (steps.toFinset.image ((L - 2) * ·))
  | [], _ => by ext k; simp [DDMOGOrnamentCycles.sites]
  | d :: rest, hpos => by
    change DDMOGOrnamentCycles.sites
      (s3ba5_blockCons (hpos d (by simp)) hL
        (s3ba5_blocks L hL rest (fun r hr => hpos r (by simp [hr])))) = _
    rw [s3ba5_blockCons_sites, s3ba5_blocks_sites L hL rest (fun r hr => hpos r (by simp [hr]))]
    ext k
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      List.mem_toFinset, List.mem_cons]
    constructor
    · rintro ((rfl | rfl) | (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩))
      · left; exact ⟨d, Or.inl rfl, rfl⟩
      · right; exact ⟨d, Or.inl rfl, rfl⟩
      · left; exact ⟨r, Or.inr hr, rfl⟩
      · right; exact ⟨r, Or.inr hr, rfl⟩
    · rintro (⟨r, rfl | hr, rfl⟩ | ⟨r, rfl | hr, rfl⟩)
      · left; left; rfl
      · right; left; exact ⟨r, hr, rfl⟩
      · left; right; rfl
      · right; right; exact ⟨r, hr, rfl⟩

private lemma s3ba5_list_sum_pos : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → 0 < x → 0 < l.sum
  | [], _, hx, _ => by cases hx
  | a :: rest, x, hx, hpos => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hr
    · omega
    · have := s3ba5_list_sum_pos hr hpos; omega

private lemma s3ba5_exists_feasible {L s : ℕ} (hL : 3 ≤ L) (hs : 1 ≤ s) (hok : L = 4 ∨ 2 ≤ s) :
    ∃ p, DDMOGOrnamentCycles.Feasible L s p := by
  by_cases hL4 : L = 4
  · subst hL4
    let steps := (List.range s).map (· + 1)
    have hpos : ∀ d ∈ steps, 0 < d := by
      intro d hd; simp [steps] at hd; rcases hd with ⟨t, _, rfl⟩; omega
    have hq : 0 < steps.sum := by
      have h1 : 1 ∈ steps := by
        simp only [steps, List.mem_map, List.mem_range]
        exact ⟨0, by omega, rfl⟩
      exact s3ba5_list_sum_pos h1 (by omega)
    refine ⟨4 * steps.sum, s3ba5_feasible_of_sites (by omega) (by omega) hq
      (s3ba5_blocks 4 (by omega) steps hpos) ?_⟩
    rw [s3ba5_blocks_sites 4 (by omega) steps hpos]
    have heq : (steps.toFinset.image (2 * ·)) ∪ (steps.toFinset.image ((4 - 2) * ·)) =
        (Finset.range s).image (fun t => 2 * (t + 1)) := by
      ext k; simp [steps]
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  · have hs2 : 2 ≤ s := by omega
    by_cases hL3 : L = 3
    · subst hL3
      let steps := (List.range (s - 1)).map (fun t => 2 ^ t)
      have hpos : ∀ d ∈ steps, 0 < d := by
        intro d hd; simp [steps] at hd; rcases hd with ⟨t, _, rfl⟩; exact Nat.pow_pos (by omega)
      have hq : 0 < steps.sum := by
        have h1 : 1 ∈ steps := by
          simp only [steps, List.mem_map, List.mem_range]
          exact ⟨0, by omega, by simp⟩
        exact s3ba5_list_sum_pos h1 (by omega)
      refine ⟨4 * steps.sum, s3ba5_feasible_of_sites (by omega) (by omega) hq
        (s3ba5_blocks 3 (by omega) steps hpos) ?_⟩
      rw [s3ba5_blocks_sites 3 (by omega) steps hpos]
      have heq : (steps.toFinset.image (2 * ·)) ∪ (steps.toFinset.image ((3 - 2) * ·)) =
          (Finset.range s).image (fun t => 2 ^ t) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, steps, List.mem_map,
          List.mem_range, Finset.mem_range]
        constructor
        · rintro (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
          · exact ⟨t + 1, by omega, by rw [pow_succ']⟩
          · exact ⟨t, by omega, by simp⟩
        · rintro ⟨t, ht, rfl⟩
          by_cases ht0 : t = 0
          · right; exact ⟨1, ⟨0, by omega, by simp⟩, by simp [ht0]⟩
          · left; exact ⟨2 ^ (t - 1), ⟨t - 1, by omega, rfl⟩, by
              rw [← pow_succ', show t - 1 + 1 = t by omega]⟩
      rw [heq, Finset.card_image_of_injective _ (Nat.pow_right_injective (by omega)),
        Finset.card_range]
    · have hL5 : 5 ≤ L := by omega
      let r := L - 2
      have hr3 : 3 ≤ r := by omega
      let steps := (List.range (s - 1)).map (fun t => 2 ^ (s - 2 - t) * r ^ t)
      have hpos : ∀ d ∈ steps, 0 < d := by
        intro d hd; simp [steps] at hd; rcases hd with ⟨t, _, rfl⟩
        exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      have hq : 0 < steps.sum := by
        have hmem : 2 ^ (s - 2) * r ^ 0 ∈ steps := by
          simp only [steps, List.mem_map, List.mem_range]
          exact ⟨0, by omega, by simp⟩
        exact s3ba5_list_sum_pos hmem (Nat.mul_pos (Nat.pow_pos (by omega)) (by simp))
      refine ⟨4 * steps.sum, s3ba5_feasible_of_sites hL (by omega) hq
        (s3ba5_blocks L hL steps hpos) ?_⟩
      rw [s3ba5_blocks_sites L hL steps hpos]
      let f : ℕ → ℕ := fun t => 2 ^ (s - 1 - t) * r ^ t
      have heq : (steps.toFinset.image (2 * ·)) ∪ (steps.toFinset.image ((L - 2) * ·)) =
          (Finset.range s).image f := by
        ext k
        simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, steps, List.mem_map,
          List.mem_range, Finset.mem_range, f]
        constructor
        · rintro (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
          · refine ⟨t, by omega, ?_⟩
            have h1 : s - 1 - t = (s - 2 - t) + 1 := by omega
            rw [h1, pow_succ', Nat.mul_assoc]
          · refine ⟨t + 1, by omega, ?_⟩
            have h1 : s - 1 - (t + 1) = s - 2 - t := by omega
            rw [h1, pow_succ']
            change 2 ^ (s - 2 - t) * (r * r ^ t) = r * (2 ^ (s - 2 - t) * r ^ t)
            rw [Nat.mul_left_comm]
        · rintro ⟨t, ht, rfl⟩
          by_cases htlast : t = s - 1
          · right
            refine ⟨2 ^ (s - 2 - (t - 1)) * r ^ (t - 1), ⟨t - 1, by omega, rfl⟩, ?_⟩
            have h1 : s - 1 - t = 0 := by omega
            have h2 : s - 2 - (t - 1) = 0 := by omega
            have h3 : (t - 1) + 1 = t := by omega
            rw [h1, h2]
            change r * (2 ^ 0 * r ^ (t - 1)) = 2 ^ 0 * r ^ t
            rw [pow_zero, one_mul, one_mul, ← pow_succ', h3]
          · left
            refine ⟨2 ^ (s - 2 - t) * r ^ t, ⟨t, by omega, rfl⟩, ?_⟩
            have h1 : s - 1 - t = (s - 2 - t) + 1 := by omega
            rw [h1, pow_succ', Nat.mul_assoc]
      rw [heq]
      have hinj : Set.InjOn f (Finset.range s : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        have hmono : ∀ u v, u < v → v < s → f u < f v := by
          intro u v huv hv
          have hstep : ∀ w, w + 1 < s → f w < f (w + 1) := by
            intro w hw
            dsimp only [f]
            have h1 : s - 1 - w = (s - 1 - (w + 1)) + 1 := by omega
            rw [h1, pow_succ', pow_succ', Nat.mul_assoc, Nat.mul_left_comm (2 ^ (s - 1 - (w + 1))) r]
            exact Nat.mul_lt_mul_of_pos_right (by omega)
              (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
          have hlt : ∀ d, u + d + 1 < s → f u < f (u + d + 1) := by
            intro d
            induction d with
            | zero => intro hd'; exact hstep u hd'
            | succ d ih =>
              intro hd'
              exact lt_trans (ih (by omega)) (hstep (u + d + 1) hd')
          have hvd : v = u + (v - u - 1) + 1 := by omega
          rw [hvd]
          exact hlt (v - u - 1) (by omega)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (hmono a b hlt hb) hab
        · exact ne_of_gt (hmono b a hgt ha) hab
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]

-- Part 4: Primitive recursive decision procedure and Computable minimumCount

private lemma s3ba5_sum_le_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ}
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

private lemma s3ba5_sum_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ ∑ x ∈ s, f x := by
  have := s3ba5_sum_le_sum (s := s) (f := fun _ => (0 : ℤ)) (g := f) h
  simpa using this

private lemma s3ba5_single_le_sum {ι : Type*} {s : Finset ι} {f : ι → ℕ} {a : ι} (ha : a ∈ s) :
    f a ≤ ∑ x ∈ s, f x := by
  classical
  have := Finset.add_sum_erase s f ha
  omega

private lemma s3ba5_nat_cast_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∑ x ∈ s, f x : ℕ) : ℤ) = ∑ x ∈ s, ((f x : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; omega

private lemma s3ba5_sum_const_int {ι : Type*} (s : Finset ι) (c : ℤ) :
    ∑ _x ∈ s, c = (s.card : ℤ) * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih]
    have h1 : ((t.card + 1 : ℕ) : ℤ) = (t.card : ℤ) + 1 := by omega
    rw [h1, Int.add_mul, one_mul, Int.add_comm]

private def s3ba5_pow (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 => s3ba5_pow a b * a

private lemma s3ba5_pow_eq (a b : ℕ) : s3ba5_pow a b = a ^ b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [s3ba5_pow, ih, pow_succ]

private lemma s3ba5_primrec_pow : Primrec₂ s3ba5_pow := by
  have hstep : Primrec₂ (fun (x : ℕ × ℕ) (p : ℕ × ℕ) => p.2 * x.1) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hrec := Primrec.nat_rec' (f := fun x : ℕ × ℕ => x.2) (g := fun _ : ℕ × ℕ => (1 : ℕ))
    (h := fun x p => p.2 * x.1) Primrec.snd (Primrec.const 1) hstep
  refine hrec.of_eq fun x => ?_
  rcases x with ⟨a, b⟩
  induction b with
  | zero => rfl
  | succ b ih => simp only [s3ba5_pow, ← ih]

private def s3ba5_bsum {α : Type*} (f : α → ℕ → ℕ) (a : α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => s3ba5_bsum f a n + f a n

private lemma s3ba5_bsum_eq_sum {α : Type*} (f : α → ℕ → ℕ) (a : α) (n : ℕ) :
    s3ba5_bsum f a n = ∑ i ∈ Finset.range n, f a i := by
  induction n with
  | zero => simp [s3ba5_bsum]
  | succ n ih => simp [s3ba5_bsum, Finset.sum_range_succ, ih]

private lemma s3ba5_primrec_bsum {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ (s3ba5_bsum f) := by
  have hstep : Primrec₂ (fun (x : α × ℕ) (p : ℕ × ℕ) => p.2 + f x.1 p.1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have hrec := Primrec.nat_rec' (f := fun x : α × ℕ => x.2) (g := fun _ : α × ℕ => (0 : ℕ))
    (h := fun x p => p.2 + f x.1 p.1) Primrec.snd (Primrec.const 0) hstep
  refine hrec.of_eq fun x => ?_
  rcases x with ⟨a, n⟩
  induction n with
  | zero => rfl
  | succ n ih => simp only [s3ba5_bsum, ← ih]

private lemma s3ba5_primrec_bexists {α : Type*} [Primcodable α] {P : α → ℕ → Prop}
    [∀ a i, Decidable (P a i)] (hP : PrimrecRel P) :
    PrimrecPred (fun x : α × ℕ => ∃ i < x.2, P x.1 i) := by
  have hind : Primrec₂ (fun a i => if P a i then (1 : ℕ) else 0) :=
    Primrec.ite hP (Primrec.const 1) (Primrec.const 0)
  have hsum : Primrec (fun x : α × ℕ => s3ba5_bsum (fun a i => if P a i then 1 else 0) x.1 x.2) :=
    s3ba5_primrec_bsum hind
  have hlt : PrimrecPred (fun x : α × ℕ => 0 < s3ba5_bsum (fun a i => if P a i then 1 else 0) x.1 x.2) :=
    Primrec.nat_lt.comp (Primrec.const 0) hsum
  refine hlt.of_eq fun x => ?_
  rw [s3ba5_bsum_eq_sum]
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    have h0 : ∑ i ∈ Finset.range x.2, (if P x.1 i then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        simp [hne i hi]
    omega
  · rintro ⟨i, hi, hPi⟩
    have hle : (if P x.1 i then 1 else 0) ≤
        ∑ j ∈ Finset.range x.2, (if P x.1 j then 1 else 0) :=
      s3ba5_single_le_sum (f := fun j => if P x.1 j then 1 else 0) (Finset.mem_range.mpr hi)
    simp only [hPi, ↓reduceIte] at hle
    omega

private lemma s3ba5_primrec_bforall {α : Type*} [Primcodable α] {P : α → ℕ → Prop}
    [∀ a i, Decidable (P a i)] (hP : PrimrecRel P) :
    PrimrecPred (fun x : α × ℕ => ∀ i < x.2, P x.1 i) := by
  have hnot : PrimrecRel (fun a i => ¬ P a i) := hP.not
  have hex : PrimrecPred (fun x : α × ℕ => ∃ i < x.2, ¬ P x.1 i) :=
    s3ba5_primrec_bexists hnot
  refine hex.not.of_eq fun x => ?_
  simp

private def s3ba5_val (u m i : ℕ) : ℕ :=
  (u / s3ba5_pow m i) % m

private def s3ba5_wPos (u m L i : ℕ) : ℕ :=
  s3ba5_val u m ((i / L) * L + (i % L + L - 1) % L)

private def s3ba5_wNeg (u m L i : ℕ) : ℕ :=
  s3ba5_val u m ((i / L) * L + (i % L + 1) % L)

private def s3ba5_hasSite (u m L k : ℕ) : Prop :=
  0 < k ∧ ∃ i < m,
    s3ba5_wPos u m L i = s3ba5_wNeg u m L i + k ∨
    s3ba5_wNeg u m L i = s3ba5_wPos u m L i + k

private instance (u m L k : ℕ) : Decidable (s3ba5_hasSite u m L k) := by
  unfold s3ba5_hasSite; infer_instance

private def s3ba5_siteCount (u m L : ℕ) : ℕ :=
  s3ba5_bsum (fun (x : (ℕ × ℕ) × ℕ) k => if s3ba5_hasSite x.1.1 x.1.2 x.2 k then 1 else 0)
    ((u, m), L) m

private def s3ba5_sumPos (u m L n k : ℕ) : ℕ :=
  s3ba5_bsum (fun (x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) i =>
    if s3ba5_wPos x.1.1.1 x.1.1.2 x.1.2.1 i = s3ba5_wNeg x.1.1.1 x.1.1.2 x.1.2.1 i + x.2
    then x.1.2.2 + s3ba5_val x.1.1.1 x.1.1.2 i + 1 else 0) (((u, m), (L, n)), k) m

private def s3ba5_sumNeg (u m L n k : ℕ) : ℕ :=
  s3ba5_bsum (fun (x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) i =>
    if s3ba5_wNeg x.1.1.1 x.1.1.2 x.1.2.1 i = s3ba5_wPos x.1.1.1 x.1.1.2 x.1.2.1 i + x.2
    then x.1.2.2 + s3ba5_val x.1.1.1 x.1.1.2 i + 1 else 0) (((u, m), (L, n)), k) m

private def s3ba5_isBij (u m : ℕ) : Prop :=
  ∀ i < m, ∀ j < m, s3ba5_val u m i = s3ba5_val u m j → i = j

private instance (u m : ℕ) : Decidable (s3ba5_isBij u m) := by
  unfold s3ba5_isBij; infer_instance

private def s3ba5_goodN (u m L n : ℕ) : Prop :=
  ∀ k < m, s3ba5_hasSite u m L k →
    k ≤ n ∧ s3ba5_sumPos u m L n k = s3ba5_sumNeg u m L n k

private instance (u m L n : ℕ) : Decidable (s3ba5_goodN u m L n) := by
  unfold s3ba5_goodN; infer_instance

private def s3ba5_feasibleNat (L s p : ℕ) : Prop :=
  3 ≤ L ∧ 0 < s ∧ 0 < p ∧
    ∃ u < s3ba5_pow (p * L) (p * L),
      s3ba5_isBij u (p * L) ∧
      s3ba5_siteCount u (p * L) L = s ∧
      ∃ n < (p * L) * (p * L) + 1, s3ba5_goodN u (p * L) L n

private instance (L s p : ℕ) : Decidable (s3ba5_feasibleNat L s p) := by
  unfold s3ba5_feasibleNat; infer_instance

-- Base-m digit extraction lemmas

private lemma s3ba5_digit_sum_lt {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ) :
    ∀ k, (∀ i < k, f i < m) → (∑ i ∈ Finset.range k, f i * m ^ i) < m ^ k
  | 0, _ => by simp
  | k + 1, hf => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := s3ba5_digit_sum_lt hm f k (fun i hi => hf i (by omega))
    have hk : f k < m := hf k (by omega)
    have h1 : f k * m ^ k + m ^ k ≤ m * m ^ k := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
    omega

private lemma s3ba5_digit_extract {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ) :
    ∀ k, (∀ i < k, f i < m) → ∀ j < k,
      ((∑ i ∈ Finset.range k, f i * m ^ i) / m ^ j) % m = f j
  | 0, _, _, hj => by omega
  | k + 1, hf, j, hj => by
    rw [Finset.sum_range_succ]
    by_cases hjk : j = k
    · subst hjk
      have hlt := s3ba5_digit_sum_lt hm f j (fun i hi => hf i (by omega))
      have hpow : 0 < m ^ j := Nat.pow_pos hm
      rw [Nat.add_comm, Nat.mul_comm (f j) (m ^ j), Nat.mul_add_div hpow,
        Nat.div_eq_of_lt hlt, add_zero, Nat.mod_eq_of_lt (hf j (by omega))]
    · have hjlt : j < k := by omega
      have hpow_split : m ^ k = m ^ j * (m * m ^ (k - j - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      have hpow : 0 < m ^ j := Nat.pow_pos hm
      rw [hpow_split, ← Nat.mul_assoc, Nat.mul_comm (f k) (m ^ j), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ hpow, Nat.mul_left_comm (f k) m,
        Nat.add_mul_mod_self_left]
      exact s3ba5_digit_extract hm f k (fun i hi => hf i (by omega)) j hjlt

-- Equivalence between Feasible L s p and s3ba5_feasibleNat L s p

private lemma s3ba5_feasible_iff (L s p : ℕ) :
    DDMOGOrnamentCycles.Feasible L s p ↔ s3ba5_feasibleNat L s p := by
  constructor
  · rintro ⟨hL, hs, hp, n, e, hcard, hbal⟩
    have hm : 0 < p * L := Nat.mul_pos hp (by omega)
    let m := p * L
    let d : ℕ → ℕ := fun i =>
      if hi : i < m then
        (e (⟨i / L, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)⟩,
            ⟨i % L, Nat.mod_lt _ (by omega)⟩)).val
      else 0
    have hd_lt : ∀ i < m, d i < m := by
      intro i hi; dsimp only [d]; rw [dif_pos hi]; exact (e _).isLt
    let u := ∑ i ∈ Finset.range m, d i * m ^ i
    have hu_lt : u < s3ba5_pow m m := by
      rw [s3ba5_pow_eq]; exact s3ba5_digit_sum_lt hm d m hd_lt
    have hval_eq : ∀ i < m, s3ba5_val u m i = d i := by
      intro i hi
      unfold s3ba5_val
      rw [s3ba5_pow_eq]
      exact s3ba5_digit_extract hm d m hd_lt i hi
    have hval_e : ∀ x : DDMOGOrnamentCycles.Position p L,
        s3ba5_val u m (x.1.val * L + x.2.val) = (e x).val := by
      intro x
      have hi : x.1.val * L + x.2.val < m := s3ba5_mul_add_lt x.1.isLt x.2.isLt
      rw [hval_eq _ hi]
      dsimp only [d]; rw [dif_pos hi]
      have hpt : ((⟨(x.1.val * L + x.2.val) / L,
          Nat.div_lt_of_lt_mul (by have h1 : x.1.val * L + x.2.val < L * p := (by rw [Nat.mul_comm L p]; exact hi); exact h1)⟩,
          ⟨(x.1.val * L + x.2.val) % L, Nat.mod_lt _ (by omega)⟩) :
          DDMOGOrnamentCycles.Position p L) = x := by
        ext
        · dsimp only
          rw [Nat.mul_comm x.1.val L, Nat.mul_add_div (by omega : 0 < L),
            Nat.div_eq_of_lt x.2.isLt, add_zero]
        · dsimp only
          rw [Nat.mul_comm x.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]
      rw [hpt]
    have hpos_idx : ∀ x : DDMOGOrnamentCycles.Position p L,
        s3ba5_wPos u m L (x.1.val * L + x.2.val) = (e (DDMOGOrnamentCycles.predecessor x)).val ∧
        s3ba5_wNeg u m L (x.1.val * L + x.2.val) = (e (DDMOGOrnamentCycles.successor x)).val := by
      intro x
      have hdiv : (x.1.val * L + x.2.val) / L = x.1.val := by
        rw [Nat.mul_comm x.1.val L, Nat.mul_add_div (by omega : 0 < L),
          Nat.div_eq_of_lt x.2.isLt, add_zero]
      have hmod : (x.1.val * L + x.2.val) % L = x.2.val := by
        rw [Nat.mul_comm x.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]
      constructor
      · unfold s3ba5_wPos; rw [hdiv, hmod]
        exact hval_e (DDMOGOrnamentCycles.predecessor x)
      · unfold s3ba5_wNeg; rw [hdiv, hmod]
        exact hval_e (DDMOGOrnamentCycles.successor x)
    let posEquiv : Fin m ≃ DDMOGOrnamentCycles.Position p L :=
      { toFun := fun i => (⟨i.val / L, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact i.isLt)⟩,
                           ⟨i.val % L, Nat.mod_lt _ (by omega)⟩)
        invFun := fun x => ⟨x.1.val * L + x.2.val, s3ba5_mul_add_lt x.1.isLt x.2.isLt⟩
        left_inv := fun i => by ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]
        right_inv := fun x => by
          ext
          · dsimp only
            rw [Nat.mul_comm x.1.val L, Nat.mul_add_div (by omega : 0 < L),
              Nat.div_eq_of_lt x.2.isLt, add_zero]
          · dsimp only
            rw [Nat.mul_comm x.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt] }
    have hpe_idx : ∀ i : Fin m, (posEquiv i).1.val * L + (posEquiv i).2.val = i.val := by
      intro i
      change (i.val / L) * L + i.val % L = i.val
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hbij : s3ba5_isBij u m := by
      intro i hi j hj heq
      rw [hval_eq i hi, hval_eq j hj] at heq
      dsimp only [d] at heq
      rw [dif_pos hi, dif_pos hj] at heq
      have hpe : posEquiv ⟨i, hi⟩ = posEquiv ⟨j, hj⟩ := e.injective (Fin.ext heq)
      exact congrArg Fin.val (posEquiv.injective hpe)
    have hsite_iff : ∀ k, s3ba5_hasSite u m L k ↔ k ∈ DDMOGOrnamentCycles.sites e := by
      intro k
      simp only [s3ba5_hasSite, DDMOGOrnamentCycles.sites, Finset.mem_erase, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk0, i, hi, hdisj⟩
        refine ⟨by omega, posEquiv ⟨i, hi⟩, ?_⟩
        have hidx := hpe_idx ⟨i, hi⟩
        have ⟨hp1, hn1⟩ := hpos_idx (posEquiv ⟨i, hi⟩)
        rw [hidx] at hp1 hn1
        rw [s3ba5_weight_eq_sub, ← hp1, ← hn1]
        rcases hdisj with h | h
        · have hsub : ((s3ba5_wPos u m L i : ℕ) : ℤ) - ((s3ba5_wNeg u m L i : ℕ) : ℤ) = (k : ℤ) := by omega
          rw [hsub, Int.natAbs_natCast]
        · have hsub : ((s3ba5_wPos u m L i : ℕ) : ℤ) - ((s3ba5_wNeg u m L i : ℕ) : ℤ) = -(k : ℤ) := by omega
          rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
      · rintro ⟨hk0, x, hkx⟩
        refine ⟨by omega, x.1.val * L + x.2.val, s3ba5_mul_add_lt x.1.isLt x.2.isLt, ?_⟩
        have ⟨hp1, hn1⟩ := hpos_idx x
        rw [s3ba5_weight_eq_sub, ← hp1, ← hn1] at hkx
        omega
    have hsite_lt : ∀ k ∈ DDMOGOrnamentCycles.sites e, k < m := by
      intro k hk
      rw [DDMOGOrnamentCycles.sites, Finset.mem_erase, Finset.mem_image] at hk
      rcases hk with ⟨_, x, _, rfl⟩
      rw [s3ba5_weight_eq_sub]
      have h1 := (e (DDMOGOrnamentCycles.predecessor x)).isLt
      have h2 := (e (DDMOGOrnamentCycles.successor x)).isLt
      omega
    have hsc : s3ba5_siteCount u m L = s := by
      unfold s3ba5_siteCount
      rw [s3ba5_bsum_eq_sum]
      have h1 : (∑ k ∈ Finset.range m, if s3ba5_hasSite u m L k then 1 else 0) =
          ((Finset.range m).filter (fun k => s3ba5_hasSite u m L k)).card := by
        rw [Finset.card_filter]
      rw [h1]
      have hset : (Finset.range m).filter (fun k => s3ba5_hasSite u m L k) =
          DDMOGOrnamentCycles.sites e := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, hsite_iff]
        exact ⟨fun h => h.2, fun h => ⟨hsite_lt k h, h⟩⟩
      rw [hset, hcard]
    have hsum_eq : ∀ n' k, 0 < k →
        ((s3ba5_sumPos u m L n' k : ℕ) : ℤ) = DDMOGOrnamentCycles.signedLabelSum n' e k ∧
        ((s3ba5_sumNeg u m L n' k : ℕ) : ℤ) = DDMOGOrnamentCycles.signedLabelSum n' e (-(k : ℤ)) := by
      intro n' k hk0
      constructor
      · unfold s3ba5_sumPos DDMOGOrnamentCycles.signedLabelSum
        rw [s3ba5_bsum_eq_sum, Finset.sum_filter, ← Equiv.sum_comp posEquiv,
          ← Fin.sum_univ_eq_sum_range, s3ba5_nat_cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hidx := hpe_idx i
        have ⟨hp1, hn1⟩ := hpos_idx (posEquiv i)
        have hv1 := hval_e (posEquiv i)
        rw [hidx] at hp1 hn1 hv1
        have hcond : (s3ba5_wPos u m L i.val = s3ba5_wNeg u m L i.val + k) ↔
            (DDMOGOrnamentCycles.weight e (posEquiv i) = (k : ℤ)) := by
          rw [s3ba5_weight_eq_sub, ← hp1, ← hn1]; omega
        simp only [hcond, hv1, DDMOGOrnamentCycles.label]
        split_ifs <;> push_cast <;> omega
      · unfold s3ba5_sumNeg DDMOGOrnamentCycles.signedLabelSum
        rw [s3ba5_bsum_eq_sum, Finset.sum_filter, ← Equiv.sum_comp posEquiv,
          ← Fin.sum_univ_eq_sum_range, s3ba5_nat_cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hidx := hpe_idx i
        have ⟨hp1, hn1⟩ := hpos_idx (posEquiv i)
        have hv1 := hval_e (posEquiv i)
        rw [hidx] at hp1 hn1 hv1
        have hcond : (s3ba5_wNeg u m L i.val = s3ba5_wPos u m L i.val + k) ↔
            (DDMOGOrnamentCycles.weight e (posEquiv i) = -(k : ℤ)) := by
          rw [s3ba5_weight_eq_sub, ← hp1, ← hn1]; omega
        simp only [hcond, hv1, DDMOGOrnamentCycles.label]
        split_ifs <;> push_cast <;> omega
    have hlin : ∀ n' (w : ℤ),
        DDMOGOrnamentCycles.signedLabelSum n' e w =
          ((Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = w)).card : ℤ) * (n' : ℤ) +
          ∑ x ∈ Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = w),
            (((e x).val : ℤ) + 1) := by
      intro n' w
      unfold DDMOGOrnamentCycles.signedLabelSum DDMOGOrnamentCycles.label
      have h1 : ∀ x, (n' : ℤ) + ((e x).val : ℤ) + 1 = (n' : ℤ) + (((e x).val : ℤ) + 1) := fun _ => by omega
      simp_rw [h1, Finset.sum_add_distrib, s3ba5_sum_const_int]
    have hsum_le : ∀ w : ℤ,
        (∑ x ∈ Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = w),
          (((e x).val : ℤ) + 1)) ≤ ((m * m : ℕ) : ℤ) := by
      intro w
      have h1 : (∑ x ∈ Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = w),
          (((e x).val : ℤ) + 1)) ≤
          ∑ _x ∈ Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = w), (m : ℤ) :=
        s3ba5_sum_le_sum fun x _ => by have := (e x).isLt; omega
      rw [s3ba5_sum_const_int] at h1
      have hcard_le : (Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = w)).card ≤ m := by
        calc (Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = w)).card
            ≤ (Finset.univ : Finset (DDMOGOrnamentCycles.Position p L)).card := Finset.card_filter_le _ _
          _ = m := by simp [m]
      have h2 : ((Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = w)).card : ℤ) * (m : ℤ) ≤
          (m : ℤ) * (m : ℤ) := by
        have hnat : (Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = w)).card * m ≤ m * m :=
          Nat.mul_le_mul_right m hcard_le
        exact_mod_cast hnat
      push_cast
      omega
    have hsum_nonneg : ∀ w : ℤ,
        0 ≤ ∑ x ∈ Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = w),
          (((e x).val : ℤ) + 1) := by
      intro w
      exact s3ba5_sum_nonneg fun x _ => by omega
    have hexN : ∃ n' < m * m + 1, s3ba5_goodN u m L n' := by
      by_cases hdiff : ∃ k ∈ DDMOGOrnamentCycles.sites e,
          (Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = (k : ℤ))).card ≠
          (Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = -(k : ℤ))).card
      · rcases hdiff with ⟨k0, hk0, hne⟩
        have hbk := (hbal k0 hk0).2
        rw [hlin n (k0 : ℤ), hlin n (-(k0 : ℤ))] at hbk
        set c1 := (Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = (k0 : ℤ))).card
        set c2 := (Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = -(k0 : ℤ))).card
        set s1 := ∑ x ∈ Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = (k0 : ℤ)), (((e x).val : ℤ) + 1)
        set s2 := ∑ x ∈ Finset.univ.filter (fun x => DDMOGOrnamentCycles.weight e x = -(k0 : ℤ)), (((e x).val : ℤ) + 1)
        have hs1_le := hsum_le (k0 : ℤ)
        have hs2_le := hsum_le (-(k0 : ℤ))
        have hs1_nn := hsum_nonneg (k0 : ℤ)
        have hs2_nn := hsum_nonneg (-(k0 : ℤ))
        have hn_le : n ≤ m * m := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : ((c2 - c1 : ℕ) : ℤ) * (n : ℤ) = s1 - s2 := by
              have hc : ((c2 - c1 : ℕ) : ℤ) = (c2 : ℤ) - (c1 : ℤ) := by omega
              rw [hc, Int.sub_mul]; omega
            have hge1 : 1 ≤ c2 - c1 := by omega
            have hmul : (n : ℤ) ≤ ((c2 - c1 : ℕ) : ℤ) * (n : ℤ) := by
              have : 1 * n ≤ (c2 - c1) * n := Nat.mul_le_mul_right n hge1
              omega
            omega
          · have h1 : ((c1 - c2 : ℕ) : ℤ) * (n : ℤ) = s2 - s1 := by
              have hc : ((c1 - c2 : ℕ) : ℤ) = (c1 : ℤ) - (c2 : ℤ) := by omega
              rw [hc, Int.sub_mul]; omega
            have hge1 : 1 ≤ c1 - c2 := by omega
            have hmul : (n : ℤ) ≤ ((c1 - c2 : ℕ) : ℤ) * (n : ℤ) := by
              have : 1 * n ≤ (c1 - c2) * n := Nat.mul_le_mul_right n hge1
              omega
            omega
        refine ⟨n, by omega, fun k _ hk => ?_⟩
        have hkm : k ∈ DDMOGOrnamentCycles.sites e := (hsite_iff k).mp hk
        have ⟨hkn, hb⟩ := hbal k hkm
        have ⟨hp1, hn1⟩ := hsum_eq n k hk.1
        exact ⟨hkn, by omega⟩
      · push_neg at hdiff
        have hm_le : m ≤ m * m := by
          have : 1 * m ≤ m * m := Nat.mul_le_mul_right m hm
          omega
        refine ⟨m, by omega, fun k hkm hk => ?_⟩
        have hk_site : k ∈ DDMOGOrnamentCycles.sites e := (hsite_iff k).mp hk
        have hc_eq := hdiff k hk_site
        have hb := (hbal k hk_site).2
        rw [hlin n (k : ℤ), hlin n (-(k : ℤ)), hc_eq] at hb
        have hbal_m : DDMOGOrnamentCycles.signedLabelSum m e k =
            DDMOGOrnamentCycles.signedLabelSum m e (-(k : ℤ)) := by
          rw [hlin m (k : ℤ), hlin m (-(k : ℤ)), hc_eq]; omega
        have ⟨hp1, hn1⟩ := hsum_eq m k hk.1
        exact ⟨by omega, by omega⟩
    exact ⟨hL, hs, hp, u, hu_lt, hbij, hsc, hexN⟩
  · rintro ⟨hL, hs, hp, u, _, hbij, hsc, n, _, hgood⟩
    have hm : 0 < p * L := Nat.mul_pos hp (by omega)
    let m := p * L
    let f : DDMOGOrnamentCycles.Position p L → Fin m :=
      fun x => ⟨s3ba5_val u m (x.1.val * L + x.2.val), Nat.mod_lt _ hm⟩
    have hfinj : Function.Injective f := by
      intro x y hxy
      have hv : s3ba5_val u m (x.1.val * L + x.2.val) = s3ba5_val u m (y.1.val * L + y.2.val) :=
        congrArg Fin.val hxy
      have hidx : x.1.val * L + x.2.val = y.1.val * L + y.2.val :=
        hbij _ (s3ba5_mul_add_lt x.1.isLt x.2.isLt) _ (s3ba5_mul_add_lt y.1.isLt y.2.isLt) hv
      ext
      · have h1 := congrArg (· / L) hidx
        rw [Nat.mul_comm x.1.val L, Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt x.2.isLt, add_zero,
            Nat.mul_comm y.1.val L, Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt y.2.isLt, add_zero] at h1
        exact h1
      · have h1 := congrArg (· % L) hidx
        rw [Nat.mul_comm x.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt,
            Nat.mul_comm y.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt y.2.isLt] at h1
        exact h1
    have hfcard : Fintype.card (DDMOGOrnamentCycles.Position p L) = Fintype.card (Fin m) := by
      simp [m]
    let e : DDMOGOrnamentCycles.Position p L ≃ Fin m :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hfcard⟩)
    let posEquiv : Fin m ≃ DDMOGOrnamentCycles.Position p L :=
      { toFun := fun i => (⟨i.val / L, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact i.isLt)⟩,
                           ⟨i.val % L, Nat.mod_lt _ (by omega)⟩)
        invFun := fun x => ⟨x.1.val * L + x.2.val, s3ba5_mul_add_lt x.1.isLt x.2.isLt⟩
        left_inv := fun i => by ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]
        right_inv := fun x => by
          ext
          · dsimp only
            rw [Nat.mul_comm x.1.val L, Nat.mul_add_div (by omega : 0 < L),
              Nat.div_eq_of_lt x.2.isLt, add_zero]
          · dsimp only
            rw [Nat.mul_comm x.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt] }
    have hpe_idx : ∀ i : Fin m, (posEquiv i).1.val * L + (posEquiv i).2.val = i.val := by
      intro i
      change (i.val / L) * L + i.val % L = i.val
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hval_e : ∀ x : DDMOGOrnamentCycles.Position p L,
        s3ba5_val u m (x.1.val * L + x.2.val) = (e x).val := fun _ => rfl
    have hpos_idx : ∀ x : DDMOGOrnamentCycles.Position p L,
        s3ba5_wPos u m L (x.1.val * L + x.2.val) = (e (DDMOGOrnamentCycles.predecessor x)).val ∧
        s3ba5_wNeg u m L (x.1.val * L + x.2.val) = (e (DDMOGOrnamentCycles.successor x)).val := by
      intro x
      have hdiv : (x.1.val * L + x.2.val) / L = x.1.val := by
        rw [Nat.mul_comm x.1.val L, Nat.mul_add_div (by omega : 0 < L),
          Nat.div_eq_of_lt x.2.isLt, add_zero]
      have hmod : (x.1.val * L + x.2.val) % L = x.2.val := by
        rw [Nat.mul_comm x.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]
      constructor
      · unfold s3ba5_wPos; rw [hdiv, hmod]; rfl
      · unfold s3ba5_wNeg; rw [hdiv, hmod]; rfl
    have hsite_iff : ∀ k, s3ba5_hasSite u m L k ↔ k ∈ DDMOGOrnamentCycles.sites e := by
      intro k
      simp only [s3ba5_hasSite, DDMOGOrnamentCycles.sites, Finset.mem_erase, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk0, i, hi, hdisj⟩
        refine ⟨by omega, posEquiv ⟨i, hi⟩, ?_⟩
        have hidx := hpe_idx ⟨i, hi⟩
        have ⟨hp1, hn1⟩ := hpos_idx (posEquiv ⟨i, hi⟩)
        rw [hidx] at hp1 hn1
        rw [s3ba5_weight_eq_sub, ← hp1, ← hn1]
        rcases hdisj with h | h
        · have hsub : ((s3ba5_wPos u m L i : ℕ) : ℤ) - ((s3ba5_wNeg u m L i : ℕ) : ℤ) = (k : ℤ) := by omega
          rw [hsub, Int.natAbs_natCast]
        · have hsub : ((s3ba5_wPos u m L i : ℕ) : ℤ) - ((s3ba5_wNeg u m L i : ℕ) : ℤ) = -(k : ℤ) := by omega
          rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
      · rintro ⟨hk0, x, hkx⟩
        refine ⟨by omega, x.1.val * L + x.2.val, s3ba5_mul_add_lt x.1.isLt x.2.isLt, ?_⟩
        have ⟨hp1, hn1⟩ := hpos_idx x
        rw [s3ba5_weight_eq_sub, ← hp1, ← hn1] at hkx
        omega
    have hsite_lt : ∀ k ∈ DDMOGOrnamentCycles.sites e, k < m := by
      intro k hk
      rw [DDMOGOrnamentCycles.sites, Finset.mem_erase, Finset.mem_image] at hk
      rcases hk with ⟨_, x, _, rfl⟩
      rw [s3ba5_weight_eq_sub]
      have h1 := (e (DDMOGOrnamentCycles.predecessor x)).isLt
      have h2 := (e (DDMOGOrnamentCycles.successor x)).isLt
      omega
    have hcard : (DDMOGOrnamentCycles.sites e).card = s := by
      have hset : (Finset.range m).filter (fun k => s3ba5_hasSite u m L k) =
          DDMOGOrnamentCycles.sites e := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, hsite_iff]
        exact ⟨fun h => h.2, fun h => ⟨hsite_lt k h, h⟩⟩
      rw [← hset, Finset.card_filter]
      unfold s3ba5_siteCount at hsc
      rw [s3ba5_bsum_eq_sum] at hsc
      exact hsc
    refine ⟨hL, hs, hp, n, e, hcard, fun k hk => ?_⟩
    have hkm : k < m := hsite_lt k hk
    have hsk : s3ba5_hasSite u m L k := (hsite_iff k).mpr hk
    have ⟨hkn, hsp⟩ := hgood k hkm hsk
    refine ⟨hkn, ?_⟩
    have hpos_eq : ((s3ba5_sumPos u m L n k : ℕ) : ℤ) = DDMOGOrnamentCycles.signedLabelSum n e k := by
      unfold s3ba5_sumPos DDMOGOrnamentCycles.signedLabelSum
      rw [s3ba5_bsum_eq_sum, Finset.sum_filter, ← Equiv.sum_comp posEquiv,
        ← Fin.sum_univ_eq_sum_range, s3ba5_nat_cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hidx := hpe_idx i
      have ⟨hp1, hn1⟩ := hpos_idx (posEquiv i)
      have hv1 := hval_e (posEquiv i)
      rw [hidx] at hp1 hn1 hv1
      have hcond : (s3ba5_wPos u m L i.val = s3ba5_wNeg u m L i.val + k) ↔
          (DDMOGOrnamentCycles.weight e (posEquiv i) = (k : ℤ)) := by
        rw [s3ba5_weight_eq_sub, ← hp1, ← hn1]; omega
      simp only [hcond, hv1, DDMOGOrnamentCycles.label]
      split_ifs <;> push_cast <;> omega
    have hneg_eq : ((s3ba5_sumNeg u m L n k : ℕ) : ℤ) = DDMOGOrnamentCycles.signedLabelSum n e (-(k : ℤ)) := by
      unfold s3ba5_sumNeg DDMOGOrnamentCycles.signedLabelSum
      rw [s3ba5_bsum_eq_sum, Finset.sum_filter, ← Equiv.sum_comp posEquiv,
        ← Fin.sum_univ_eq_sum_range, s3ba5_nat_cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hidx := hpe_idx i
      have ⟨hp1, hn1⟩ := hpos_idx (posEquiv i)
      have hv1 := hval_e (posEquiv i)
      rw [hidx] at hp1 hn1 hv1
      have hcond : (s3ba5_wNeg u m L i.val = s3ba5_wPos u m L i.val + k) ↔
          (DDMOGOrnamentCycles.weight e (posEquiv i) = -(k : ℤ)) := by
        rw [s3ba5_weight_eq_sub, ← hp1, ← hn1]; omega
      simp only [hcond, hv1, DDMOGOrnamentCycles.label]
      split_ifs <;> push_cast <;> omega
    rw [← hpos_eq, ← hneg_eq, hsp]

-- Primitive recursiveness of s3ba5_feasibleNat

private lemma s3ba5_primrec_val :
    Primrec (fun x : (ℕ × ℕ) × ℕ => s3ba5_val x.1.1 x.1.2 x.2) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst)
      (s3ba5_primrec_pow.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    (Primrec.snd.comp Primrec.fst)

private lemma s3ba5_primrec_wPos :
    Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => s3ba5_wPos x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  have hu : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hm : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hL : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.2) := Primrec.snd
  have hidx : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
      (x.2 / x.1.2) * x.1.2 + (x.2 % x.1.2 + x.1.2 - 1) % x.1.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_div.comp hi hL) hL)
      (Primrec.nat_mod.comp
        (Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.nat_mod.comp hi hL) hL)
          (Primrec.const 1))
        hL)
  exact s3ba5_primrec_val.comp ((hu.pair hm).pair hidx)

private lemma s3ba5_primrec_wNeg :
    Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => s3ba5_wNeg x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  have hu : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hm : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hL : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.2) := Primrec.snd
  have hidx : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
      (x.2 / x.1.2) * x.1.2 + (x.2 % x.1.2 + 1) % x.1.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_div.comp hi hL) hL)
      (Primrec.nat_mod.comp
        (Primrec.nat_add.comp (Primrec.nat_mod.comp hi hL) (Primrec.const 1))
        hL)
  exact s3ba5_primrec_val.comp ((hu.pair hm).pair hidx)

private lemma s3ba5_primrec_hasSite :
    PrimrecPred (fun x : ((ℕ × ℕ) × ℕ) × ℕ => s3ba5_hasSite x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  have hinner : PrimrecRel (fun (a : ((ℕ × ℕ) × ℕ) × ℕ) (i : ℕ) =>
      s3ba5_wPos a.1.1.1 a.1.1.2 a.1.2 i = s3ba5_wNeg a.1.1.1 a.1.1.2 a.1.2 i + a.2 ∨
      s3ba5_wNeg a.1.1.1 a.1.1.2 a.1.2 i = s3ba5_wPos a.1.1.1 a.1.1.2 a.1.2 i + a.2) := by
    have hwp : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        s3ba5_wPos p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2) :=
      s3ba5_primrec_wPos.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    have hwn : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        s3ba5_wNeg p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2) :=
      s3ba5_primrec_wNeg.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    have hk : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2) :=
      Primrec.snd.comp Primrec.fst
    exact (Primrec.eq.comp hwp (Primrec.nat_add.comp hwn hk)).or
      (Primrec.eq.comp hwn (Primrec.nat_add.comp hwp hk))
  have hm : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hex := (s3ba5_primrec_bexists hinner).comp (Primrec.id.pair hm)
  exact (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).and hex

private lemma s3ba5_primrec_siteCount :
    Primrec (fun x : (ℕ × ℕ) × ℕ => s3ba5_siteCount x.1.1 x.1.2 x.2) := by
  have hstep : Primrec₂ (fun (x : (ℕ × ℕ) × ℕ) (k : ℕ) =>
      if s3ba5_hasSite x.1.1 x.1.2 x.2 k then (1 : ℕ) else 0) :=
    Primrec.ite s3ba5_primrec_hasSite (Primrec.const 1) (Primrec.const 0)
  have hm : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
  exact (s3ba5_primrec_bsum hstep).comp Primrec.id hm

private lemma s3ba5_primrec_sumPos :
    Primrec (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      s3ba5_sumPos x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) := by
  have hstep : Primrec₂ (fun (x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (i : ℕ) =>
      if s3ba5_wPos x.1.1.1 x.1.1.2 x.1.2.1 i = s3ba5_wNeg x.1.1.1 x.1.1.2 x.1.2.1 i + x.2
      then x.1.2.2 + s3ba5_val x.1.1.1 x.1.1.2 i + 1 else 0) := by
    have hum : Primrec (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hL : Primrec (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hn : Primrec (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hk : Primrec (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hwp := s3ba5_primrec_wPos.comp ((hum.pair hL).pair Primrec.snd)
    have hwn := s3ba5_primrec_wNeg.comp ((hum.pair hL).pair Primrec.snd)
    have hv := s3ba5_primrec_val.comp (hum.pair Primrec.snd)
    exact Primrec.ite (Primrec.eq.comp hwp (Primrec.nat_add.comp hwn hk))
      (Primrec.nat_add.comp (Primrec.nat_add.comp hn hv) (Primrec.const 1))
      (Primrec.const 0)
  have hm : Primrec (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  exact (s3ba5_primrec_bsum hstep).comp Primrec.id hm

private lemma s3ba5_primrec_sumNeg :
    Primrec (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      s3ba5_sumNeg x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) := by
  have hstep : Primrec₂ (fun (x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (i : ℕ) =>
      if s3ba5_wNeg x.1.1.1 x.1.1.2 x.1.2.1 i = s3ba5_wPos x.1.1.1 x.1.1.2 x.1.2.1 i + x.2
      then x.1.2.2 + s3ba5_val x.1.1.1 x.1.1.2 i + 1 else 0) := by
    have hum : Primrec (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hL : Primrec (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hn : Primrec (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hk : Primrec (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hwp := s3ba5_primrec_wPos.comp ((hum.pair hL).pair Primrec.snd)
    have hwn := s3ba5_primrec_wNeg.comp ((hum.pair hL).pair Primrec.snd)
    have hv := s3ba5_primrec_val.comp (hum.pair Primrec.snd)
    exact Primrec.ite (Primrec.eq.comp hwn (Primrec.nat_add.comp hwp hk))
      (Primrec.nat_add.comp (Primrec.nat_add.comp hn hv) (Primrec.const 1))
      (Primrec.const 0)
  have hm : Primrec (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  exact (s3ba5_primrec_bsum hstep).comp Primrec.id hm

private lemma s3ba5_primrec_isBij :
    PrimrecPred (fun x : ℕ × ℕ => s3ba5_isBij x.1 x.2) := by
  have hinner : PrimrecRel (fun (a : (ℕ × ℕ) × ℕ) (j : ℕ) =>
      s3ba5_val a.1.1 a.1.2 a.2 = s3ba5_val a.1.1 a.1.2 j → a.2 = j) := by
    have h1 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => s3ba5_val p.1.1.1 p.1.1.2 p.1.2) :=
      s3ba5_primrec_val.comp Primrec.fst
    have h2 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => s3ba5_val p.1.1.1 p.1.1.2 p.2) :=
      s3ba5_primrec_val.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    have heq := Primrec.eq.comp h1 h2
    have hij : PrimrecPred (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2 = p.2) :=
      Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    exact (heq.not.or hij).of_eq fun _ => imp_iff_not_or.symm
  have hm1 : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.2) := Primrec.snd.comp Primrec.fst
  have hforj : PrimrecRel (fun (a : ℕ × ℕ) (i : ℕ) =>
      ∀ j < a.2, s3ba5_val a.1 a.2 i = s3ba5_val a.1 a.2 j → i = j) :=
    (s3ba5_primrec_bforall hinner).comp (Primrec.id.pair hm1)
  exact (s3ba5_primrec_bforall hforj).comp (Primrec.id.pair Primrec.snd)

private lemma s3ba5_primrec_goodN :
    PrimrecPred (fun x : (ℕ × ℕ) × (ℕ × ℕ) => s3ba5_goodN x.1.1 x.1.2 x.2.1 x.2.2) := by
  have hinner : PrimrecRel (fun (a : (ℕ × ℕ) × (ℕ × ℕ)) (k : ℕ) =>
      s3ba5_hasSite a.1.1 a.1.2 a.2.1 k →
        k ≤ a.2.2 ∧ s3ba5_sumPos a.1.1 a.1.2 a.2.1 a.2.2 k =
          s3ba5_sumNeg a.1.1 a.1.2 a.2.1 a.2.2 k) := by
    have hhs : PrimrecPred (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
        s3ba5_hasSite p.1.1.1 p.1.1.2 p.1.2.1 p.2) :=
      s3ba5_primrec_hasSite.comp
        (((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
          Primrec.snd)
    have hle : PrimrecPred (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.2 ≤ p.1.2.2) :=
      Primrec.nat_le.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hsp := Primrec.eq.comp s3ba5_primrec_sumPos s3ba5_primrec_sumNeg
    exact (hhs.not.or (hle.and hsp)).of_eq fun _ => imp_iff_not_or.symm
  have hm : Primrec (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2) := Primrec.snd.comp Primrec.fst
  exact (s3ba5_primrec_bforall hinner).comp (Primrec.id.pair hm)

private lemma s3ba5_primrec_feasibleNat :
    PrimrecPred (fun x : (ℕ × ℕ) × ℕ => s3ba5_feasibleNat x.1.1 x.1.2 x.2) := by
  have hL : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  have hs : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
  have hp : Primrec (fun x : (ℕ × ℕ) × ℕ => x.2) := Primrec.snd
  have hm : Primrec (fun x : (ℕ × ℕ) × ℕ => x.2 * x.1.1) := Primrec.nat_mul.comp hp hL
  have hN : PrimrecRel (fun (a : ((ℕ × ℕ) × ℕ) × ℕ) (n : ℕ) =>
      s3ba5_goodN a.2 (a.1.2 * a.1.1.1) a.1.1.1 n) := by
    have hu : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    have hm' : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2 * p.1.1.1.1) :=
      hm.comp (Primrec.fst.comp Primrec.fst)
    have hL' : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1) :=
      hL.comp (Primrec.fst.comp Primrec.fst)
    exact s3ba5_primrec_goodN.comp ((hu.pair hm').pair (hL'.pair Primrec.snd))
  have hexN : PrimrecRel (fun (x : (ℕ × ℕ) × ℕ) (u : ℕ) =>
      ∃ n < (x.2 * x.1.1) * (x.2 * x.1.1) + 1, s3ba5_goodN u (x.2 * x.1.1) x.1.1 n) :=
    (s3ba5_primrec_bexists hN).comp
      (Primrec.id.pair
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (hm.comp Primrec.fst) (hm.comp Primrec.fst))
          (Primrec.const 1)))
  have hU : PrimrecRel (fun (x : (ℕ × ℕ) × ℕ) (u : ℕ) =>
      s3ba5_isBij u (x.2 * x.1.1) ∧
      s3ba5_siteCount u (x.2 * x.1.1) x.1.1 = x.1.2 ∧
      ∃ n < (x.2 * x.1.1) * (x.2 * x.1.1) + 1, s3ba5_goodN u (x.2 * x.1.1) x.1.1 n) := by
    have h1 := s3ba5_primrec_isBij.comp (Primrec.snd.pair (hm.comp Primrec.fst))
    have h2 := Primrec.eq.comp
      (s3ba5_primrec_siteCount.comp ((Primrec.snd.pair (hm.comp Primrec.fst)).pair (hL.comp Primrec.fst)))
      (hs.comp Primrec.fst)
    exact h1.and (h2.and hexN)
  have hexU : PrimrecPred (fun x : (ℕ × ℕ) × ℕ =>
      ∃ u < s3ba5_pow (x.2 * x.1.1) (x.2 * x.1.1),
        s3ba5_isBij u (x.2 * x.1.1) ∧
        s3ba5_siteCount u (x.2 * x.1.1) x.1.1 = x.1.2 ∧
        ∃ n < (x.2 * x.1.1) * (x.2 * x.1.1) + 1, s3ba5_goodN u (x.2 * x.1.1) x.1.1 n) :=
    (s3ba5_primrec_bexists hU).comp (Primrec.id.pair (s3ba5_primrec_pow.comp hm hm))
  exact (Primrec.nat_le.comp (Primrec.const 3) hL).and
    ((Primrec.nat_lt.comp (Primrec.const 0) hs).and
      ((Primrec.nat_lt.comp (Primrec.const 0) hp).and hexU))

private def s3ba5_isValid (x : ℕ × ℕ) : Prop :=
  3 ≤ x.1 ∧ 1 ≤ x.2 ∧ (x.1 = 4 ∨ 2 ≤ x.2)

private instance (x : ℕ × ℕ) : Decidable (s3ba5_isValid x) := by
  unfold s3ba5_isValid; infer_instance

private lemma s3ba5_primrec_isValid : PrimrecPred s3ba5_isValid :=
  (Primrec.nat_le.comp (Primrec.const 3) Primrec.fst).and
    ((Primrec.nat_le.comp (Primrec.const 1) Primrec.snd).and
      ((Primrec.eq.comp Primrec.fst (Primrec.const 4)).or
        (Primrec.nat_le.comp (Primrec.const 2) Primrec.snd)))

private def s3ba5_searchBool (x : ℕ × ℕ) (p : ℕ) : Bool :=
  decide (if s3ba5_isValid x then s3ba5_feasibleNat x.1 x.2 p else True)

private lemma s3ba5_rfind_dom (x : ℕ × ℕ) :
    (Nat.rfind (fun p => Part.some (s3ba5_searchBool x p))).Dom := by
  apply Nat.rfind_dom.mpr
  by_cases hv : s3ba5_isValid x
  · obtain ⟨p, hp⟩ := s3ba5_exists_feasible hv.1 hv.2.1 hv.2.2
    refine ⟨p, ?_, fun _ => trivial⟩
    simp [s3ba5_searchBool, hv, (s3ba5_feasible_iff x.1 x.2 p).mp hp]
  · refine ⟨0, ?_, fun _ => trivial⟩
    simp [s3ba5_searchBool, hv]

private def s3ba5_find (x : ℕ × ℕ) : ℕ :=
  (Nat.rfind (fun p => Part.some (s3ba5_searchBool x p))).get (s3ba5_rfind_dom x)

private lemma s3ba5_computable_find : Computable s3ba5_find := by
  have h1 : PrimrecPred (fun y : (ℕ × ℕ) × ℕ =>
      if s3ba5_isValid y.1 then s3ba5_feasibleNat y.1.1 y.1.2 y.2 else True) := by
    have hvalid : PrimrecPred (fun y : (ℕ × ℕ) × ℕ => s3ba5_isValid y.1) :=
      s3ba5_primrec_isValid.comp Primrec.fst
    exact (hvalid.not.or s3ba5_primrec_feasibleNat).of_eq fun y => by
      by_cases hv : s3ba5_isValid y.1 <;> simp [hv]
  have hpred : Primrec₂ s3ba5_searchBool := by
    rcases h1 with ⟨inst, hprim⟩
    refine hprim.of_eq fun y => ?_
    change decide _ = s3ba5_searchBool y.1 y.2
    unfold s3ba5_searchBool
    congr 1
  have hpart : Partrec (fun x : ℕ × ℕ => Nat.rfind (fun p => Part.some (s3ba5_searchBool x p))) :=
    Partrec.rfind hpred.to_comp
  refine Partrec.of_eq hpart fun x => ?_
  exact Part.eq_some_iff.mpr (Part.get_mem (s3ba5_rfind_dom x))

private def s3ba5_minimumCount (x : ℕ × ℕ) : Option ℕ :=
  bif decide (s3ba5_isValid x) then some (s3ba5_find x) else none

private lemma s3ba5_computable_minimumCount : Computable s3ba5_minimumCount := by
  have hval : Primrec (fun x : ℕ × ℕ => decide (s3ba5_isValid x)) := by
    rcases s3ba5_primrec_isValid with ⟨inst, hprim⟩
    refine hprim.of_eq fun x => ?_
    congr 1
  exact Computable.cond hval.to_comp
    (Computable.option_some.comp s3ba5_computable_find)
    (Computable.const none)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨s3ba5_minimumCount, s3ba5_computable_minimumCount, ?_⟩
  intro L s hL hs
  by_cases hok : L = 4 ∨ 2 ≤ s
  · have hv : s3ba5_isValid (L, s) := ⟨hL, hs, hok⟩
    simp only [s3ba5_minimumCount, hv, decide_true, cond_true]
    have hmem : s3ba5_find (L, s) ∈ Nat.rfind (fun p => Part.some (s3ba5_searchBool (L, s) p)) :=
      Part.get_mem (s3ba5_rfind_dom (L, s))
    constructor
    · have hspec := Nat.rfind_spec hmem
      simp only [Part.mem_some_iff, s3ba5_searchBool, hv, ↓reduceIte] at hspec
      exact (s3ba5_feasible_iff L s _).mpr (of_decide_eq_true hspec.symm)
    · intro q hq
      have hmin := Nat.rfind_min hmem hq
      simp only [Part.mem_some_iff, s3ba5_searchBool, hv, ↓reduceIte] at hmin
      intro hfq
      exact of_decide_eq_false hmin.symm ((s3ba5_feasible_iff L s q).mp hfq)
  · have hnv : ¬ s3ba5_isValid (L, s) := fun h => hok h.2.2
    simp only [s3ba5_minimumCount, hnv, decide_false, cond_false]
    intro p
    have hs1 : s = 1 := by omega
    have hL4 : L ≠ 4 := fun h => hok (Or.inl h)
    subst hs1
    exact s3ba5_infeasible_s1_ne4 hL hL4
