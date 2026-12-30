import Fibonacci987.SuffixCore
-- Split from @vincentkoc's suffix sieve for A273003 for parallel kernel verification.
open FibSuffix FibRunner FibAffine FibHost FibChain FibSlices

namespace LowTwo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_0 : part 0 (59179619407473602822*10^94) 179 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_7 : part (59179619407473602827277960560565074140317396868498667001348166780431174473921*10^94) (59179619454817967383727043999003279894479491831844400411251501844445099087463165910727*10^91) 179 (tree root0) 0 = true := by decide +kernel
end LowTwo

namespace LowThree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_3 : part (500000000000000000000000000000000001*10^23) (5000000000000001000000000000000000000000000001*10^13) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_10 : part (591796194079653*10^59) (591796194074736023*10^58) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_17 : part (591796686766*10^71) (59179668676192114*10^67) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_24 : part (59179619993*10^78) (59179619407473602827220627105489*10^58) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_31 : part (591796194074736028272206271004526283*10^58) (93493389049472146545402543009603134*10^59) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_38 : part (5917961442444555257468080092749737695341*10^58) (59179619407473602827712324399400492*10^63) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_45 : part (591796194074736028272206271054304908417157400000000000000000000000000000000000000000001*10^14) (59179619998170896891066645477*10^72) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_52 : part (591796194074736028272206*10^80) (5917961940747360287649924144624586*10^70) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_59 : part (59661416691*10^95) (59179619407473602822014133427973992632716194144*10^60) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_66 : part (59179619407473659170187354703*10^80) (591796194074736591706856575136868404163626752*10^64) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_73 : part (591796194079470454875763133355983129079260142539214440000001*10^51) (59179619407947537184761482384616304758903773646*10^64) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_80 : part (5917961424180547575647205397325948111062812177*10^67) (591796142900846*10^98) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a2_0 : part 0 (10^114) 114 (tree root2) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a7_1 : part (5517731564694311630728266*10^89) (55177315646943116841167387946428446611163220659*10^67) 114 (tree root7) 0 = true := by decide +kernel
end LowThree

namespace LowFour
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_1 : part (1000000001*10^5) (1000001000001*10^6) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_8 : part (100000001*10^22) (101*10^29) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_15 : part (10000000000000000000000000001*10^10) (2*10^38) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_22 : part (5000000000000000000100001*10^17) (50000000000000000100100000000001*10^10) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_29 : part (5000000010000000010000001*10^17) (5000000100000010000001*10^20) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_36 : part 510000000000000000000000000100000000000100 (511000000000000000000000001*10^15) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_43 : part (5912000000000000000000000000000001*10^11) (5912001000000000000000000000000000000001*10^5) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_50 : part (591791000000000000001000001*10^20) (59179600000000000000000000001000000000001*10^6) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_57 : part (59179614000000000000000000000001*10^17) (59179614100000000000001*10^26) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_64 : part (4366300954*10^41) (59179614420001*10^37) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_71 : part 5917961940700000000000000000000000000000000000011000 (591796194070001*10^37) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_78 : part (596619083*10^44) (5912988812697000000000000000000000000000001*10^11) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_85 : part (59179111204613*10^41) (59179619407473000000000000000000000000000010000001*10^5) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_92 : part (591796194074731*10^41) (59179619407473100001*10^36) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_99 : part (5917961940747360000000000000000000000001*10^17) (5917961940747360100000000000000000000001*10^17) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_106 : part 5917961940747360200000000000000000000000000000001000000010 (5917961940747360200011*10^36) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_113 : part (591796194024906732*10^41) (5917961940747360230000000000000000000100000000001*10^10) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_120 : part (5917463647832435411*10^41) (5917961442449472229*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_127 : part (93493389049472146540000000000000000000001*10^19) (585190574114214*10^46) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_134 : part (591796194074736564*10^43) (59179619998170896891000000000000000000000000000000001*10^8) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_141 : part (59179619407473602827200000000000000000000000001*10^15) (591796194074736028272010000000001*10^29) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_148 : part (5912988812697018543954*10^41) (591791112046686765633400000000000000000001*10^21) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_155 : part (5917961945166039*10^47) (5917966867619211920192000000000000000000000000000000000001*10^5) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_162 : part (591796194074736023299*10^43) (59179619407473602827220000000000000011*10^26) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_169 : part (93493389098642855052975*10^41) (54688382*10^57) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_176 : part (5917961940747360282722060000000000000000000001*10^19) (59179619407473602827225000000000000000000000000000001*10^12) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_183 : part (591298881269208*10^51) (59174636478329276169353*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_190 : part (5917961940747360282722067100000000000000000001*10^20) (5917961940747365100793405*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_197 : part (591631133*10^58) (59179111204668671580310845*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_204 : part 5917961940747360282722067600000000000000000000000000000000000001000 (59179619407473607744783*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_211 : part (591298881269203551*10^50) 59174636478324359197403359600000000000000000000000000000000000000010 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_218 : part 59179619407473602827220627600000000000000000000100000000000000001000 (591796194074736028272206763001*10^38) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_225 : part (9398508623454782*10^52) (5419668094981811*10^53) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_232 : part (5917961940747360282722012934*10^41) (59179619407473602827220627100000000000001001*10^25) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_239 : part (591796636931640694*10^51) (5966141669154834386256477312*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_246 : part (591796144244455525746808051*10^43) (59179619402490673777967982176*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_253 : part 5917961940747360282771232903900000000000000000000000000000000000001000 (591796194074736510079390393180000000000000000001*10^22) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_260 : part (541966804571210720100521112755000000000000000000000000000000000001*10^5) (59129888126472872624122162*10^45) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_267 : part (591796194074736028222470725882*10^41) (59179619407473602827220101638000000000000000000001*10^21) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_274 : part (591796194561450284297*10^50) (591796199981708968910611463*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_281 : part (5917463642859302*10^56) (59179111204618846282892717899*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_288 : part (5917961940747360282727796051073*10^41) (591796194074736028272779605605100000000001*10^30) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_295 : part (59179619998170896393701288*10^46) (5917966867619211920197979773327*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_302 : part (591746364783243591971641889639*10^43) (59179111204668676568082288049183*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_309 : part (59179619407473602822064953708471000000000000000000100000000000000001*10^5) 5917961940747360282206495370847600000000000000000000000000000100000010000 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_316 : part (5917961945664824820148821*10^48) (59179663698*10^62) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_323 : part (591298886186772700877483523677501*10^41) (59174636478373529380495519373*10^45) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_330 : part (59179619407473602301753282426583300000000000000000001*10^21) 59179619407473602301753287409512400000000000000000100000000000000000000001 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_337 : part (591796194074785292726049258199174*10^41) (591796194079653099874251195963*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_344 : part (5419668045712102514506016804*10^47) (59014652308868380167306392377*10^46) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_351 : part (5917961940742382988401010317*10^47) (5917961940747315196777072235913647*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_358 : part (5917961940747365917068565751368684000001*10^35) (5917961940747365917068565751368689000000000001*10^29) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_365 : part (5917966867619216664424553284448*10^44) (59661416691548395715429177771231141*10^40) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_372 : part (5917463647832909896233034367193496*10^42) (59179111204663411947998326870755374*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_379 : part (591796194074783461633253604288252*10^43) (59179619407478346163823663222337363*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_386 : part (591796194074783466555208582036714*10^43) (59179619407478838850028638419783*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_393 : part (9349338904942708670913056835065*10^45) (934938718366629718788475556*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_400 : part (5917955344084843542*10^58) (5917961442496816*10^61) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_407 : part (591796194079470454875713303024660838*10^41) (5917961940794704548757631333543335*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_414 : part (591796194079470946572958103354285*10^44) (5917961940799123217892401873846746*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_421 : part (934933890499491900770015470852558344*10^41) (98311351099644*10^63) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_428 : part (591791161789*10^66) (5917961447188881334419646835169527403*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_435 : part (5917961945481796733349845954*10^50) (5917961945481796738322973019469870858*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_442 : part (591796194548179673837270921797127294*10^42) (591796194548179673837762136687225*10^45) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_449 : part (59661416649318274711205691*10^52) (93443559706*10^67) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_456 : part (59174631213286475645648890690193*10^47) (59179116938942625*10^62) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_463 : part (59179614241805475706642767693229713743*10^41) (591796142418054757558124814142*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_470 : part (591796142418054757564720539781266237*10^43) (591796142418054757564725456753146587*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_477 : part (591796147335075309236209669430940959*10^43) (59179619168776847704288523030946386776*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_484 : part (54196112755175390284436908182935866310300000000000000000000000000000001*10^9) (590141310072118032571838799148808437*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_491 : part (591791924849274632437113759227452*10^47) (5917919293290350405906*10^58) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_498 : part (591791929827333632404680455011266736761*10^41) (5917919298273336324046804550112667367720000010000001*10^28) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_505 : part (5917919298273336373216054310682107397220000000000000000000001*10^19) (591791929827333681673821215586613780351*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_512 : part (591796846841419011857450162570435679537*10^41) (59661486045345359803180641591161290488*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a3_0 : part 0 (10^80) 80 (tree root3) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_4 : part (25851967874104881682925349058029768*10^45) (258519678741726956016*10^59) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_11 : part (2585196787417269872701406900854882633*10^43) (2585196787417571520695777106730737024*10^43) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a6_0 : part 0 (10^80) 80 (tree root6) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a10_0 : part 0 (10^80) 80 (tree root10) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_5 : part (5512392762044915*10^64) (5517296689820259161941796960007521*10^46) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_12 : part (5517731564694311140336525*10^55) (551773156469431168411139940317338792*10^44) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_19 : part (551773156469431168411673879464284912336*10^41) (551773156469431168411673879910400252956*10^41) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_26 : part (5517731564699818359935004568410173497*10^43) (551773156572936760027009845857327440096*10^41) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_33 : part (55623585915*10^69) (10^80) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_0 : part 0 (10^80) 80 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a23_0 : part 0 (10^80) 80 (tree root23) 0 = true := by decide +kernel
end LowFour

namespace LowFive
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_5 : part 200000000000002 (10100001001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_12 : part 10000000000000010020 (1000010101*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_19 : part 1001000000000010000010 (200000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_26 : part (100010000000000001*10^6) (102000000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_33 : part (50000000001003*10^11) 5000000001000100000002000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_40 : part 5000002000000000000010100 5000010000002000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_47 : part (50010001*10^17) (5001100000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_54 : part 5100001000000000000000100 (510100000000000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_61 : part (59000000000000000002*10^6) 59000000001000000001001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_68 : part (591000000000101*10^12) (5910000011*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_75 : part (59611000001*10^16) (983*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_82 : part (59170000000000001000001*10^5) (59170000000110001*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_89 : part (5901900000001*10^16) (59168*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_96 : part 59179000001000000000001000001 59179001000000000001000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_103 : part 591298001000000000000000000001 (59174600010000000000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_110 : part (59179600000010001*10^13) 591796000101000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_117 : part 5912983000000000000100000000100 (5917457*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_124 : part (5917961101*10^21) (59179660000000000101*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_131 : part (43613278*10^24) (54196680001*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_138 : part (5917961400000000100000001*10^7) 59179614000010000000000010000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_145 : part 59179663000000000000000001000010 (59616508*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_152 : part (591298881000001*10^18) (5917463190000000000000001*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_159 : part 591796194000100000000000000011000 (59179619401001*10^19) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_166 : part 596614161000000000000000000000011 (596619038*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_173 : part (591298881700001*10^19) (5917463642000010001*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_180 : part 5917961940000020000000000000000001 5917961940010000100000000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_187 : part 5917966862000000000000100000010000 (5966085503*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_194 : part 54688387542000000000000000000000010 (59129872615*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_201 : part (591796188460000001*10^17) (5917961940200000000001001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_208 : part (59179619407001*10^21) (591796194071000000010001*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_215 : part 93493384066000000000000000000010000 93493389093000000000000000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_222 : part (591631133882*10^24) (591746364783000000011*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_229 : part 591796194074000000000000100000100100 (591796194074000000012*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_236 : part 591796194079010010000000000000001000 (5917961945610001*10^20) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_243 : part (9349338848*10^26) (93493389049901000001*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_250 : part (59129888126920011*10^20) (5917308580738*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_257 : part 5917961940244000000000001000000000010 (5917961940736*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_264 : part (5917961940747000001000000000002*10^6) (59179619407470010000000000011*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_271 : part 5917966867619010000000000000000001000 (5966141669153*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_278 : part (54196680407395*10^24) (54196680457126000010001*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_285 : part (59174636478865*10^24) (5917911120466300000000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_292 : part (59179619407467*10^24) (591796194074730000000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_299 : part (59179619407478001000000000001*10^9) (5917961940747810000100000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_306 : part (59655800086*10^27) (59661416691543000010000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_313 : part (541961875*10^30) (54196680457121001*10^22) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_320 : part 591746364783243000000000000000000010100 (59174636478373001*10^22) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_327 : part (59179619402490110000000000001*10^10) 591796194074233000000000000000100000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_334 : part 591796194074736000000000010000001000001 591796194074736000000200000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_341 : part (5917961999314*10^26) 591796199981708000001000000000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_348 : part (934933735338527*10^24) (9349338904947260000000000000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_355 : part (5468838754229*10^27) (59124806147001*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_362 : part (59178068830405*10^26) (591791112046686200000001*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_369 : part (5917961940731859*10^24) (5917961940742387001*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_376 : part (591796194074736500000000000010001*10^7) (59179619407473650000000200000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_383 : part (5917961945664337001000000001*10^12) (59179619998169*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_390 : part (5966146088813*10^27) (93443559758*10^29) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_397 : part (54196680452148981*10^24) (5419668045712102500010000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_404 : part (59173085807338259*10^24) (5917463647821*10^28) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_411 : part (59179614424445500000000000000100001*10^6) (59179614424499691*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_418 : part (591796194074736041000001*10^17) 59179619407473654000000000000010000010010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_425 : part (591796194074736590000101*10^17) (591796194074736590100000002*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_432 : part (59179619998170844000000001*10^15) (59179619998662546*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_439 : part 59666333663498043000000000000000000001000 (9349333970198878*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_446 : part (5419668040739599450000000001*10^14) (541966804571262850000100000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_453 : part (591298881269758642000000000001*10^12) (59174138175514*10^28) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_460 : part (59179111795365*10^28) (591796039908584358*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_467 : part 591796194074285168000000000000000000110000 (591796194074733631000000001000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_474 : part (5917961940747834611000000000100001*10^8) 591796194074783466000000000001000010000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_481 : part (591796194079601433000000100001*10^12) (591796194079650608*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_488 : part (591796686761978431000000001*10^15) (591796686766895408*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_495 : part (934933890494773097000000000000001*10^9) (934933890494778075010000000000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_502 : part 5419668045764232319000000100000000000000010 (5419668094934941816*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_509 : part (5916311338*10^33) (5917463149586963589*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_516 : part (5917911129*10^33) (5917955344084843542001*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_523 : part 5917961940744475954000000000000000000000100 (5917961940744973267000000001*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_530 : part (59179619407947045430000100000000010001*10^5) (59179619407947045430100000000000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_537 : part 5917961940794709460000000000000000000010001 (5917961940794752162*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_544 : part (5917961999863862483*10^24) (591796199986442305501*10^22) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_551 : part (596614166910270471600000000000000001*10^7) (5966141669151973489*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_558 : part (9393525694352619441*10^24) (436132782657*10^32) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_565 : part (54688387594847382772*10^24) (59014652355782234188*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_572 : part (591746358651014*10^29) (59174636426762923291000001*10^18) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_579 : part (591791161789734193800000001*10^17) (59179603948107069461*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_586 : part (5917961940990415058*10^25) (5917961945431916627500000000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_593 : part (591796194548179175532*10^23) (5917961945481796230100100001*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_600 : part (59179619454817967387*10^24) 59179619454817967388000000000100000001001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_607 : part (59179619459236636916*10^24) 59179619459734939239000000000000010000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_614 : part (5917966862453642798700001001*10^16) (59179668673755*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_621 : part (93493339266896043873*10^24) (93493389091105555154*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_628 : part (54191608559070508866*10^25) (541966806378686434077*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_635 : part (5912938565271758*10^29) (59129883457714*10^31) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_642 : part 591746312132864756456000000000000000000001001 (591746312181044470276000000000000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_649 : part (59179165118666887*10^28) (5917961368024390670210000000000000001*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_656 : part (59179614241805425926100000000001*10^13) (591796142418054702253*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_663 : part (59179614241805475756400000000101*10^13) (59179614241805475756400001000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_670 : part (591796142418059176238001*10^21) (59179614241805967453600000001*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_677 : part 591796142900841994764000000001000000000000001 (591796142900890174433*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_684 : part (591796191687768477047000000000000000001*10^6) (591796196505789029704*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_691 : part (596614114884362953510000000000101*10^12) 596614114884367870581000000000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_698 : part (93493384800071845289800000000000001*10^10) (9349338972793322*10^29) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_705 : part (5419611275517539023460000000000000001*10^9) (54196112755175390284481*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_712 : part (5912936213302461334063101*10^21) (591293621330246625108201*10^22) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_719 : part (5917411090771457309328*10^24) (5917411582473800209936*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_726 : part (59179147089892121*10^29) (5917919138139312305617*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_733 : part (591791929329035974932*10^25) (59179192976137666*10^29) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_740 : part 5917919298273336324041000000000000000011000100 5917919298273336324041000000001000010000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_747 : part (5917919298273336324046002000000000000001*10^6) 5917919298273336324090000000000000010000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_754 : part (5917919298273385095973000000000001*10^12) (59179192982733855932860000000010000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_761 : part (591791929876503872263101*10^22) (5917919298765087996793*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_768 : part (5917968468414190118574000000000000100001*10^6) (591796846841419060037600001*10^19) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_775 : part (5966198434880911443*10^27) (5966198926095107000503*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_782 : part (9349385619525461277956*10^24) (934987736523*10^34) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a1_4 : part (65296540603*10^35) (10^46) 46 (tree root1) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_3 : part (134598682974406715786*10^25) 1345986829744502576125000000000000000000001000 46 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a7_0 : part 0 (10^46) 46 (tree root7) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_6 : part (2585128973493364033377*10^24) (258515917937*10^34) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_13 : part (258519678063997639791*10^25) (25851967874104881611*10^26) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_20 : part (258519678741726956084100100011*10^16) (2585196787417269560844*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_27 : part (2585196787448455542456*10^24) (2585196787729129383062*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_34 : part 2585430933782916510942000000000000000000000010 2588216333791456390118000000000000000001001000 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_41 : part (289783996833039*10^31) (5652835218762093199449000001*10^18) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a11_0 : part 0 (10^46) 46 (tree root11) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_2 : part (931580782445800917452700000000000001*10^10) (9362300872490869301968*10^24) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_9 : part (93628799205452133051661*10^23) (9362879920545218508836*10^24) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a18_0 : part 0 (7256829840583743866*10^27) 46 (tree root18) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_0 : part 0 (173029743*10^36) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_7 : part (624682530504369181231*10^24) (50284735889067541078*10^26) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_14 : part (5077413218480659872858*10^24) (5512392272647622187372*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_21 : part (5517296145055484864249*10^24) (5517296689385320014521*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_28 : part (5517731020865619858985*10^24) (5517731510212941025722*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_35 : part (5517731564606651155361*10^24) (5517731564640923118178*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_42 : part (551773156469431168411100000011*10^16) (55177315646943116841110002001*10^17) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_49 : part (551773156469431168416600000000000001*10^10) (5517731564694311684662*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_56 : part (5517731564694861361649*10^24) 5517731564694866700446000001000000000000001000 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_63 : part (5517731569156563985965*10^24) (5517731623612546158827*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_70 : part (5517786032730949757872*10^24) (5517786086128326740692*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_77 : part (55623530408872912110400000000000001*10^11) (55623530408872912164880010000001*10^14) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a22_0 : part 0 (10^46) 46 (tree root22) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_2 : part (63291207187911891*10^28) (63712002985988*10^31) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_9 : part (637120544409572054552*10^24) (637125761087830023*10^27) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a29_0 : part 0 (10^46) 46 (tree root29) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a36_0 : part 0 (10^46) 46 (tree root36) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a40_3 : part (4325464988370146007923*10^24) (4325464988741286710543*10^24) 46 (tree root40) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a46_0 : part 0 (3572888700016035205262000000001*10^15) 46 (tree root46) 0 = true := by decide +kernel
end LowFive
