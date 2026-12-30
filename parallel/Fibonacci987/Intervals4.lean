import Fibonacci987.SuffixCore
-- Split from @vincentkoc's suffix sieve for A273003 for parallel kernel verification.
open FibSuffix FibRunner FibAffine FibHost FibChain FibSlices

namespace LowTwo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_4 : part (5917961*10^143) (5912*10^154) 179 (tree root0) 0 = true := by decide +kernel
end LowTwo

namespace LowThree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_0 : part 0 (11*10^33) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_7 : part (591796681*10^58) (591796194079*10^58) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_14 : part (5917961940747360282727000000000000000000000000000000001*10^25) (59179619407965309917*10^61) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_21 : part (59179619407473602827220627105*10^58) (59179619407473104524415691931*10^59) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_28 : part (591796194074736028272206271059278*10^59) (5917961442444555257468080092749*10^62) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_35 : part (591796194074736028272255441768*10^66) (5917961442444*10^84) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_42 : part (591746364783243591974033591671551*10^67) (59179619407473602827220627105435658*10^65) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_49 : part (591791112046686765633488993580505971072794*10^61) (5917961940747360282722062715287891254552048580000001*10^51) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_56 : part (59179619456643321334793703465*10^76) (591796194074238715467744441723923478974099137121*10^58) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_63 : part (5917961940747360230175328242658380181355239337146*10^59) (5917961940747360230175377915*10^80) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_70 : part (5917961940747834616382366323883357043333*10^70) (59179668671*10^99) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_77 : part (591796194548179673837270439995949665*10^76) (54*10^111) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_84 : part (591791929827333632409508379096114889675322*10^72) (5966198434393202021537064694099497907999562104591446531*10^59) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_0 : part 0 (10^114) 114 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a9_0 : part 0 (10^114) 114 (tree root9) 0 = true := by decide +kernel
end LowThree

namespace LowFour
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_5 : part (1010000000000001*10^10) (10000001000001*10^14) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_12 : part (10000000000000000001*10^16) (100000000000000000001000001*10^10) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_19 : part 500000000000000000000000000000010000000101 (500000000000000000000000010000001*10^9) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_26 : part (5000000000001001*10^26) (50000000001000000000000000000001*10^10) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_33 : part (500010000000010000000001*10^18) 500100000000000100000000000000000000000100 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_40 : part (591*10^41) (59100001*10^36) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_47 : part (59174000001*10^35) (59179000000000001*10^29) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_54 : part (591796100000100000000000000000001*10^15) (591796600000000000100000001*10^21) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_61 : part (5917961940000000000000000000000000000101*10^10) (59179619401*10^39) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_68 : part (5966141664*10^41) (5912988817*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_75 : part (59179619407400000000000000000000001*10^18) (591796194079*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_82 : part (591796194074700000000001*10^30) (59179619998170000000000000000000000001*10^16) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_89 : part (59179668676192*10^41) (5419663067*10^46) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_96 : part (9349338904947210000000000000000000000001*10^16) (591298881269701300000000000000000000000000000000001*10^6) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_103 : part (9349338904947701*10^41) (5912988812697018000000000000000000000001*10^18) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_110 : part (59661416691548348000001*10^35) (54196680457121072500000000000000000000000001*10^15) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_117 : part (591796194566433262*10^41) (59661416691548397*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_124 : part (5917961940747360287000000000001*10^29) (5917961940747852974000000000000000001*10^23) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_131 : part (59179619407473602811*10^41) (59179619407473602822000001001*10^32) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_138 : part (5916311*10^55) (5917911612163067*10^46) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_145 : part (5917961999817089689150000000000000000001*10^22) (596614658612678453296*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_152 : part (5917961940747360282722000000001*10^32) (5917961940747360282727000000000000000100000000000001*10^11) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_159 : part (5912988817*10^54) (5917911120466867656334301*10^39) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_166 : part (591796194074785297981700000001*10^34) (59179619998170846071775*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_173 : part (591796194024906737779674000000000000000000000001*10^17) (591796194074736023299172*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_180 : part (591796686761921192019229000000000000001*10^26) (934933392191916430290148*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_187 : part (59179619407473602329917760000001*10^34) (5917961940747360282722062000000000000000100001*10^20) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_194 : part (5966141669154834884559287000000000000000000000000000001*10^11) (93493871831*10^55) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_201 : part (5917961940747360282224759300000000000000000000000000000001*10^9) (591796194074736028272206220000000000001000000000000001*10^13) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_208 : part (59661416193245533910339846*10^41) (93493389049472146545402045*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_215 : part (591796194074720512652345744*10^41) (591796194074736028266699551*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_222 : part (591796199483405163094303*10^44) (59179668676192119201927371*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_229 : part (591796144244450547*10^51) (5917961940249067377796798733*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_236 : part 591796194074736028764992466500000000000000000000000000000000000000010 (5917961940747852979817037401*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_243 : part (59129380913175150275175125767*10^41) (59174636428593*10^56) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_250 : part (5917961940747360282722062293400000000000000100000000001*10^15) 5917961940747360282722062293900000000000000000000001000000000000000010 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_257 : part (591796686761921192019224591690000000000000000000000000000001*10^10) (5966141669154834889476254766*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_264 : part (5917961442444555257468038336*10^43) (591796194024906737779674618118*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_271 : part (5917961940747360282722502850000000000001*10^31) (591796194074736028769815172306*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_278 : part (93493389049477*10^57) (541966804571210720100057159239000000000000000000001*10^21) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_285 : part (5917961940742387154677444417239001*10^38) (5917961940747360232996411570591*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_292 : part 591796194074736077442498112188200000000000000000000000000000000000000100 (5917961940747852979812811062888*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_299 : part (5419668*10^66) (58519057*10^65) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_306 : part (59179619407472051260078806*10^47) (591796194074736023296780207*10^46) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_313 : part (591796194074736028717263793*10^46) (59179619407473656919645311929444*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_320 : part (9349338909864285*10^57) (541966804571210725313037696891208*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_327 : part (591796194024906732519923458294*10^44) (59179619407467006*10^57) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_334 : part (591796194074736023017537791067079000000000001*10^29) (591796194074736023509239969060955*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_341 : part (596614161932455334989281104015299*10^41) (596619083986339*10^59) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_348 : part (5917911120466862490713523599381730000000000000000000000000001*10^14) (59179614424445500918941103514504*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_355 : part (5917961940747365917068067458453754*10^41) (5917961940747365917068565253065879*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_362 : part (5917961940796535636565049311243968*10^41) (5917961945664337867706921257099858*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_369 : part (54196680457126285511840337028576344*10^41) (59129888121997*10^62) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_376 : part (59179619407428516822500851650243*10^44) (59179619407473363135773311125343649*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_383 : part (59179619407478346163823663238833088001*10^38) (59179619407478346163823663720630278000000000000000000000000000000000001*10^5) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_390 : part (59179619998175531238561091217268226*10^41) (59179668676197843632748494485501325*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_397 : part (5912988812645409909*10^58) (591746364788977359730199736170780272*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_404 : part (591796194079420673764989*10^53) (591796194079470454377410597044440246*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_411 : part (591796194079470454875763133355983129101*10^38) (5917961940794704548757631825251*10^46) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_418 : part (59179668626836*10^63) (59179668676666591652208*10^54) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_425 : part (591298881733765246523*10^57) (591746364267629282749292306583*10^48) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_432 : part (591796194548129843556222730884*10^48) (591796194548174690809126399360976172*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_439 : part (5917961945481796738372704399900327984000000002*10^32) (5917961945481796738372704399900327989000000000000001000000000000001*10^11) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_446 : part (591796194597349884093079524581*10^48) (591796199465141678967359785617*10^48) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_453 : part (5419668566072755716075313656928*10^48) (59129883955022958276*10^59) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_460 : part (591796142418004927288440061*10^52) (59179614241805425926196763451883977627*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_467 : part (59179614241805475756472053973259481110000000000000000001*10^23) (5917961424180547575647205397325948111500000000000000000000000000001001*10^9) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_474 : part (5917961424672244713344*10^57) (5917961429008414964666*10^57) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_481 : part (5966141197023343350467076*10^54) (934933848000226755651634210822767043220000000000000000000000000000000001*10^7) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_488 : part (591741158*10^71) (591791421629731232422037718588532366*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_495 : part (591791929827333632404182157419751043869*10^41) (59179192982733363240468040523067673*10^45) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_502 : part (591791929827333632404680947703166033985*10^41) (59179192982733363240950837904638303053*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_509 : part (5917919298278745040520456319357*10^49) (591791929876503877180185913129273*10^47) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_516 : part (93493856195*10^69) (10^80) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_1 : part (258512110309159*10^65) (258519600047608204051690420402045529026*10^41) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_8 : part (2585196787417269560841682011679538524240000000000001*10^28) (25851967874172695608416851302468835938*10^42) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_15 : part (2588216333791456390118136*10^55) (28975270670388357462817025873519*10^48) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_2 : part (9362879920545213305119250662580707728*10^43) (936287992059729707831059001*10^53) 80 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_2 : part (50729075724428902017862*10^57) (50729510609619176331638805033*10^51) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_9 : part (551773151021788916961924315627552005588*10^41) (55177315641505368157360176561354*10^48) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_16 : part (55177315646943116841167387946428446176700000000000000000000001*10^18) (551773156469431168411673879464284466111000001000000000000000001*10^17) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_23 : part (551773156469431169545620994529904000286*10^41) (5517731564694361758881*10^58) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_30 : part (551778608177957800180028925489979*10^47) (551778608612837131750447303425449151325*10^41) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a15_1 : part (6371200794547814968*10^60) (63712007945478669488074933741929747984*10^41) 80 (tree root15) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a20_0 : part 0 (10^80) 80 (tree root20) 0 = true := by decide +kernel
end LowFour

namespace LowFive
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_2 : part (1000102*10^5) (11101*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_9 : part (100100000002*10^6) 1000000000002010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_16 : part (1001000000011*10^8) (20001*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_23 : part (1011*10^19) (1000000000000000011*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_30 : part 5000000000000011100010000 5000000000001000110000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_37 : part (5000000100001000001*10^6) 5000000200000010000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_44 : part 5000100010000000000000001 5000110010000000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_51 : part (501002*10^19) (50200001*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_58 : part 54000000001000100000000001 54000010000000100000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_65 : part (93000000000000011*10^9) (541000000000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_72 : part (5960000000001000001*10^8) (5960000010001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_79 : part 5912000000100000000000100001 (5912000100000011*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_86 : part 5966000000000000000000000020 (9349000000000000000002*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_93 : part (5917400100000001*10^13) (59174101*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_100 : part 93498000000001000000000010000 541961000000000100000000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_107 : part (59179100020000001*10^13) (591791100000001*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_114 : part 934933001000000000000000001000 (4858002*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_121 : part 5917961000000000100000000000010 5917961000001000000100000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_128 : part (5917966100002*10^18) (596614600000000100001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_135 : part (591746360000000000000000001*10^5) 59179111001000000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_142 : part 59179619000000000200000000001000 (5917961900000200000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_149 : part (43165795*10^25) (5419668040000001*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_156 : part 591796149000000000000000000010000 (5917961940000000000000101001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_163 : part (5917961990000110001*10^14) (591796199010000010001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_170 : part (5419667484*10^24) 5419668099000000000000000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_177 : part (59179614470000000000000101*10^8) 5917961940000000000000010000001001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_184 : part (5917961945000010011*10^15) (591796194501000000010000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_191 : part (9349338958*10^24) (54141877048*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_198 : part (59178063852*10^24) 59179111209000100000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_205 : part 59179619402100001000000000000000010 59179619407000000000010000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_212 : part (591796686710010000001*10^14) (59661416198*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_219 : part (54196680457600010000000001*10^10) (590146572258*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_226 : part (591796144243*10^24) (59179614473*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_233 : part (591796194079000000000000011*10^9) (591796194079000000010002*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_240 : part (5917966867660000001*10^17) 596614166910000000000000010000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_247 : part (5419668045716*10^24) (5468838754229000001*10^18) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_254 : part (5917911120466000000010000001*10^9) (591795539325*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_261 : part 5917961940742001000000010000000010000 (5917961940742101*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_268 : part 5917961945669000000010000000000010000 (59179619998120100000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_275 : part (9349338904947000000000001*10^12) (9349879*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_282 : part (59129888126970000001*10^18) (59163113886513000000000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_289 : part (59179614424937*10^24) 59179619402490000000000100000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_296 : part (5917961940747310011*10^19) 59179619407478000000000010010000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_303 : part (59179619998170000000000000000001*10^6) (59179663195851*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_310 : part (9349338904947700000000000000101*10^7) (93498207011428*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_317 : part (591298831439425000000000001*10^12) 591298881269706000000000000000000000020 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_324 : part (59179553440374000000001*10^16) (5917961442444501001*10^20) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_331 : part (59179619407473100000100000000001*10^7) (591796194074731001000000000002*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_338 : part (59179619407478500001*10^19) (5917961940796580000000000100001*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_345 : part (59661416193245001*10^22) 596614166915488000000000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_352 : part (541916083290717100000000000001*10^10) (5419668045214898000000000000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_359 : part (591631138865131*10^25) (5917463647334132*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_366 : part (5917961442444555000000000001*10^12) (5917961496*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_373 : part (591796194074736000000010000000001*10^7) (59179619407473600001000001000001*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_380 : part 5917961940747852001000000000000000000010 (5917961940796530000000001*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_387 : part (5917966867619216000100001*10^15) (5966141161941521*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_394 : part (934982070114238800000000000000001*10^7) (436630090486*10^29) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_401 : part (591298383453*10^29) (5912988812696*10^28) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_408 : part (591791112046686240000000000000000001*10^5) (59179111209580613*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_415 : part 59179619407423321000000000000000000000010 (591796194074238291000000000000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_422 : part (591796194074736540100001000000001*10^8) (5917961940747365900000000000000101*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_429 : part (591796194079653560001*10^20) (59179619456643373000001000000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_436 : part (59661411116*10^30) 59661416691548340000000000000000000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_443 : part (93498798708518801*10^24) (43663009546946226*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_450 : part (5912480619782656240000000000001*10^11) (591298831439969359*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_457 : part (59174685643065*10^28) (59179111204618*10^28) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_464 : part (591796193463391*10^27) (5917961940249531850000000000000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_471 : part (59179619407478346100000000000111*10^10) (5917961940747834610000001001001*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_478 : part (59179619407478346610000000000001*10^10) 591796194074783958000000000000000100000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_485 : part (59179619998175033400001*10^19) (5917961999817553171*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_492 : part (59661416691592305001*10^22) (596663336634938727*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_499 : part (54146805*10^35) (5419618215483788488*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_506 : part (59129872610834189*10^26) (591298881264540409100000000000000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_513 : part (591746856485172429200000000001*10^13) (59179111204142115430000000000001*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_520 : part (59179614916118872*10^26) (5917961940291428107*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_527 : part (59179619407947040400100000000000001*10^8) (59179619407947045430000000000000000101*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_534 : part 5917961940794704548000010000000000000001001 (5917961940794704548002*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_541 : part (5917961945114472683000000000000001*10^9) 5917961945612775493000001000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_548 : part 5917966867666654248000000000000000000001100 (5961168531152453486*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_555 : part (9349338904944680518*10^24) (93493389049949190070000000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_562 : part (5419668040035608051*10^25) (54196680400356080565101*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_569 : part (59129888173376524160000000001*10^15) (5912988817337657338*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_576 : part (59179111201281282979*10^24) (591791112510125634201*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_583 : part (59179614963535287554*10^24) (59179619404046856557000000001*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_590 : part (59179619454812984355000000000001*10^12) (59179619454817469035*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_597 : part 59179619454817967383000000000100100000000001 59179619454817967383000001010000000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_604 : part (5917961945481796738811*10^22) (5917961945481796787500100000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_611 : part (59179619946514654178*10^24) (59179663646425344893*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_618 : part 59661416649318274716010000000000000000000100 (59661416698587988197*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_625 : part (93498207068033043*10^27) (98311351042619967844001*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_632 : part (5419668566072755716511*10^23) (54688382808358806052501*10^22) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_639 : part (591298839555793800288*10^24) (5917413390042467047*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_646 : part (591791169373910194*10^27) (59179116938942670063100000001*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_653 : part (5917961424135634211*10^26) (59179614241800492728300000000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_660 : part (591796142418054757061000010000000001*10^9) (59179614241805475751400000100001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_667 : part (591796142418054757569000000001000001*10^9) (591796142418054757569000010000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_674 : part (59179614246722442155400000001*10^16) 591796142467224471389000100000000000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_681 : part (591796147335518826256*10^24) (591796191189465664412*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_688 : part (591796634607988000597*10^24) 596116801032567161432000000000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_695 : part (93448471595116691*10^28) (9349338480002212748*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_702 : part (5414130981001*10^33) (54191188849344719651*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_709 : part (58519578298318276*10^29) (5912433922724099868275*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_716 : part (5916368679835923092323*10^24) (591741109072162262276100001*10^19) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_723 : part (5917914216292339248255*10^24) (5917914216297312324225000001*10^18) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_730 : part (59179192484927463243760000001*10^17) (5917919293240525567767*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_737 : part (5917919298272*10^33) (591791929827333134106000000001000000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_744 : part 5917919298273336324046000000000000000001010010 (59179192982733363240460000000010000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_751 : part (591791929827333632995801*10^22) (5917919298273336373216010000000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_758 : part (59179192982782533480220000000001*10^14) (5917919298278253397296*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_765 : part (5917919780075739831214*10^24) (591796343*10^37) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_772 : part (5966193451318727536956*10^24) (5966198434393202021532000000001*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_779 : part (934938561410074732174*10^25) (9349385614608945424321*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a1_1 : part (641699905826658086577400000000000100001*10^7) (6416999058266705092628*10^24) 46 (tree root1) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_0 : part 0 (1345447506*10^36) 46 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_7 : part (1890117662710218489*10^27) (689661603309563796*10^28) 46 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_3 : part (2517387474634703846594*10^24) (254857867167919*10^31) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_10 : part (25851967196032415892*10^26) 2585196719603553815290000000000000000000000010 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_17 : part 2585196787417269560841000000000000000000001000 2585196787417269560841000000000100100000000100 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_24 : part 2585196787417269872732000000000000000000000100 (2585196787417293975321000001*10^18) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_31 : part (258519980704975128755*10^25) (258540964702679814176*10^25) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_38 : part (2890746123495632556435*10^24) (2897527067038835746213*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_45 : part (5964785167202514176578*10^24) (10^46) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a15_0 : part 0 (10^46) 46 (tree root15) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_6 : part (9362879920028045701474*10^24) (9362879920545213300273*10^24) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_13 : part (93670879281255365859*10^26) (98873652778574175*10^29) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a18_4 : part (7259778095946164456733*10^24) (10^46) 46 (tree root18) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_4 : part (178462049046992786994*10^24) (178462094653035338061*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_11 : part 5072951060961917633118000000000000000000010001 (5072951060961962255683*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_18 : part (5512392717477904376204*10^24) (5512397224296278118847*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_25 : part (5517297714976279958421*10^24) (5517731020810641210792000001*10^18) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_32 : part (5517731515768096943498*10^24) (551773156415053681039700000000000001*10^10) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_39 : part (551773156469431163028300000001*10^16) 5517731564694311630773000000000000000000000010 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_46 : part 5517731564694311684116000000100010000000000001 (5517731564694311684116000101000000001*10^9) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_53 : part (551773156469431614636800000001*10^16) (55177315646943617588860000001*10^17) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_60 : part (5517731564699867398669001*10^21) (5517731569151125143715*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_67 : part (551773602684761731967700001*10^19) (551773602689778*10^31) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_74 : part (551784491581465*10^31) (5523633230368969291141*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_81 : part (556280916507526259*10^28) (56202414354866184730890001*10^20) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a26_0 : part 0 (10^46) 46 (tree root26) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_6 : part (63712007945478669483300000000000001*10^10) 637120079454786694880000000000100000000000100 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_13 : part (684192175541990825942*10^24) (58088621431*10^35) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a33_0 : part 0 (10^46) 46 (tree root33) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a40_0 : part 0 (43251000111644656494*10^26) 46 (tree root40) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a43_0 : part 0 (10^46) 46 (tree root43) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a46_4 : part (3583098635288384761644*10^24) (10^46) 46 (tree root46) 0 = true := by decide +kernel
end LowFive
