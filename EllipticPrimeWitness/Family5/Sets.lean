import Balance

namespace Family.Balance
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
section

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 29) := ⟨by decide⟩
theorem table7_29 : Local 7 5 29 4 3 [1] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 71) := ⟨by decide⟩
theorem table7_71 : Local 7 5 71 10 36 [20, 30, 32, 48] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

theorem clean7 : NoClass 7 5 :=
  pair (by unfold Balanced; decide) table7_29 table7_71
    (by decide) (by decide) (by decide +kernel)
#print axioms clean7
end
section

local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 23) := ⟨by decide⟩
theorem table11_23 : Local 11 6 23 2 6 [1] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

local instance : Fact (Nat.Prime 25037) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 25037) := ⟨by decide⟩
theorem table11_25037 : Local 11 6 25037 2276 18 [3151, 6027] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

theorem clean11 : NoClass 11 6 :=
  pair (by unfold Balanced; decide) table11_23 table11_25037
    (by decide) (by decide) (by decide +kernel)
#print axioms clean11
end
section

local instance : Fact (Nat.Prime 3079) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 3079) := ⟨by decide⟩
theorem table19_3079 : Local 19 1 3079 162 21 [1, 1441, 2235] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

local instance : Fact (Nat.Prime 191) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 191) := ⟨by decide⟩
theorem table19_191 : Local 19 1 191 10 32 [5, 6, 32, 107, 121, 177] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

theorem clean19 : NoClass 19 1 :=
  pair (by unfold Balanced; decide) table19_3079 table19_191
    (by decide) (by decide) (by decide +kernel)
#print axioms clean19
end
section

local instance : Fact (Nat.Prime 4831) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 4831) := ⟨by decide⟩
theorem table23_4831 : Local 23 14 4831 210 14 [1] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

local instance : Fact (Nat.Prime 3359) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 3359) := ⟨by decide⟩
theorem table23_3359 : Local 23 14 3359 146 32 [812, 2432, 2580, 3028, 3036] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

theorem clean23 : NoClass 23 14 :=
  pair (by unfold Balanced; decide) table23_4831 table23_3359
    (by decide) (by decide) (by decide +kernel)
#print axioms clean23
end
section

local instance : Fact (Nat.Prime 223) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 223) := ⟨by decide⟩
theorem table37_223 : Local 37 15 223 6 6 [1] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

local instance : Fact (Nat.Prime 1777) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 1777) := ⟨by decide⟩
theorem table37_1777 : Local 37 15 1777 48 16 [222, 1024, 1659, 1775] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

theorem clean37 : NoClass 37 15 :=
  pair (by unfold Balanced; decide) table37_223 table37_1777
    (by decide) (by decide) (by decide +kernel)
#print axioms clean37
end
section

local instance : Fact (Nat.Prime 26833) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 26833) := ⟨by decide⟩
theorem table43_26833 : Local 43 2 26833 624 14 [1] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

local instance : Fact (Nat.Prime 30187) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 30187) := ⟨by decide⟩
theorem table43_30187 : Local 43 2 30187 702 54 [3758, 7259, 8835, 13912, 18180, 18498, 26417] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

theorem clean43 : NoClass 43 2 :=
  pair (by unfold Balanced; decide) table43_26833 table43_30187
    (by decide) (by decide) (by decide +kernel)
#print axioms clean43
end
section

local instance : Fact (Nat.Prime 3359) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 3359) := ⟨by decide⟩
theorem table73_3359 : Local 73 49 3359 46 32 [24, 140, 759, 1491, 2373, 3152, 3208] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

local instance : Fact (Nat.Prime 293) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 293) := ⟨by decide⟩
theorem table73_293 : Local 73 49 293 4 42 [1, 17, 59, 69, 148, 149, 196] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

theorem clean73 : NoClass 73 49 :=
  pair (by unfold Balanced; decide) table73_3359 table73_293
    (by decide) (by decide) (by decide +kernel)
#print axioms clean73
end
section

local instance : Fact (Nat.Prime 2671) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 2671) := ⟨by decide⟩
theorem table89_2671 : Local 89 8 2671 30 14 [1] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

local instance : Fact (Nat.Prime 179) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 179) := ⟨by decide⟩
theorem table89_179 : Local 89 8 179 2 45 [9, 13, 17, 20, 36, 46, 68, 135, 139, 142, 145, 153, 169, 172] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

theorem clean89 : NoClass 89 8 :=
  pair (by unfold Balanced; decide) table89_2671 table89_179
    (by decide) (by decide) (by decide +kernel)
#print axioms clean89
end
section

local instance : Fact (Nat.Prime 103) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 103) := ⟨by decide⟩
theorem table17_103 : Local 17 0 103 6 42 [1] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

local instance : Fact (Nat.Prime 647) := ⟨by norm_num⟩
local instance : NeZero (2:ZMod 647) := ⟨by decide⟩
theorem table17_647 : Local 17 0 647 38 216 [43, 53, 67, 218, 221, 293, 300, 306, 316, 338, 372, 445, 468, 555, 607] := by
  apply make_local (by decide) (by decide) (by decide +kernel)
  intro i hi hc
  interval_cases i <;> revert hc <;> decide +kernel

theorem clean17 : NoClass 17 0 :=
  pair (by unfold Balanced; decide) table17_103 table17_647
    (by decide) (by decide) (by decide +kernel)
#print axioms clean17
end

end Family.Balance
