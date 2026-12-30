import Fibonacci987.SuffixCore
-- Split from @vincentkoc's suffix sieve for A273003 for parallel kernel verification.
open FibSuffix FibRunner FibAffine FibHost FibChain FibSlices

namespace LowTwo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_6 : part (591796194074736023*10^147) (59179619407473602827277960560565074140317396868498667001348166780431174473921*10^94) 179 (tree root0) 0 = true := by decide +kernel
end LowTwo

namespace LowThree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_2 : part (1001*10^47) (500000000000000000000000000000000001*10^23) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_9 : part (5917961999817*10^59) (591796194079653*10^59) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_16 : part (591796686761921*10^67) (591796686766*10^71) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_23 : part (59129888126970185439057847727*10^60) (59179619993*10^78) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_30 : part (59179619407965309912399*10^70) (591796194074736028272206271004526283*10^58) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_37 : part (591796194074736028277123243994004925339*10^58) (5917961442444555257468080092749737695341*10^58) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_44 : part (5419*10^97) (591796194074736028272206271054304908417157400000000000000000000000000000000000000000001*10^14) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_51 : part (596614166915483488*10^85) (591796194074736028272206*10^80) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_58 : part (591796194074736028272779605605650741403173968689001*10^55) (59661416691*10^95) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_65 : part (93493389049472146022556965153825283395471071394129*10^58) (59179619407473659170187354703*10^80) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_72 : part (591796194079420624594270133*10^84) (591796194079470454875763133355983129079260142539214440000001*10^51) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_79 : part (591796142418054757514999153552072455591959259616667558*10^59) (5917961424180547575647205397325948111062812177*10^67) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a1_0 : part 0 (10^114) 114 (tree root1) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a7_0 : part 0 (5517731564694311630728266*10^89) 114 (tree root7) 0 = true := by decide +kernel
end LowThree

namespace LowFour
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_0 : part 0 (1000000001*10^5) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_7 : part 100000000000000000001000000100 (100000001*10^22) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_14 : part (10000000000000000000001*10^15) (10000000000000000000000000001*10^10) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_21 : part (50000000000000000000002*10^19) (5000000000000000000100001*10^17) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_28 : part (500000000100000000000010000001*10^12) (5000000010000000010000001*10^17) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_35 : part (50100000000000000001*10^22) 510000000000000000000000000100000000000100 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_42 : part 59600000000001000000000000000000000000010000 (5912000000000000000000000000000001*10^11) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_49 : part (54196100000000000000000000001*10^18) (591791000000000000001000001*10^20) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_56 : part (54191603*10^41) (59179614000000000000000000000001*10^17) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_63 : part (5917961990000000100000000001*10^22) (4366300954*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_70 : part (591796194020000000000000000000001000000001*10^10) 5917961940700000000000000000000000000000000000011000 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_77 : part (59179619407900001*10^36) (596619083*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_84 : part (54196182154311*10^41) (59179111204613*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_91 : part (591746856480438*10^41) (591796194074731*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_98 : part (5917961442444550001*10^38) (5917961940747360000000000000000000000001*10^17) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_105 : part (59179614424445059*10^41) 5917961940747360200000000000000000000000000000001000000010 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_112 : part (59174636478324359601*10^39) (591796194024906732*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_119 : part (54196680457121072010000000000000000001*10^22) (5917463647832435411*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_126 : part (5917966862636282875*10^41) (93493389049472146540000000000000000000001*10^19) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_133 : part (5917961940747360282700000000001*10^30) (591796194074736564*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_140 : part (59179619407423871546*10^42) (59179619407473602827200000000000000000000000001*10^15) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_147 : part (54196680407395*10^49) (5912988812697018543954*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_154 : part (59179619407473602876490000000000000000000001*10^19) (5917961945166039*10^47) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_161 : part (591796194024906737271*10^43) (591796194074736023299*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_168 : part (59661416691548*10^50) (93493389098642855052975*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_175 : part (59179619407473602827220100000000000001*10^27) (5917961940747360282722060000000000000000000001*10^19) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_182 : part (541966804073907815174*10^45) (591298881269208*10^51) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_189 : part (5917961940747360282722067000000000000000000000001*10^17) (5917961940747360282722067100000000000000000001*10^20) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_196 : part (541966809498181670847*10^46) (591631133*10^58) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_203 : part (5917961940747360282722062700000000000000000001*10^21) 5917961940747360282722067600000000000000000000000000000000000001000 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_210 : part (54196680457121072*10^51) (591298881269203551*10^50) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_217 : part (5917961940747360282722062710000000000001*10^28) 59179619407473602827220627600000000000000000000100000000000000001000 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_224 : part (59661465861267845329105655*10^42) (9398508623454782*10^52) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_231 : part (59179619407473104524415691930000000000001*10^28) (5917961940747360282722012934*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_238 : part (5917961945664332133479323997000000000000000000000001*10^17) (591796636931640694*10^51) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_245 : part (59179111204668626733067302619*10^41) (591796144244455525746808051*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_252 : part (59179619407473602827220622983*10^41) 5917961940747360282771232903900000000000000000000000000000000000001000 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_259 : part (9349338904947263824264*10^48) (541966804571210720100521112755000000000000000000000000000000000001*10^5) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_266 : part (5917961940747310452441512*10^46) (591796194074736028222470725882*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_273 : part (59179619407478529793192*10^48) (591796194561450284297*10^50) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_280 : part (59129888121*10^61) (5917463642859302*10^56) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_287 : part (59179619407473602827227632971*10^43) (5917961940747360282727796051073*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_294 : part (59179619456145023*10^55) (59179619998170896393701288*10^46) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_301 : part (591298881269701854830661116*10^46) (591746364783243591971641889639*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_308 : part (59179619407473602822064908894162*10^41) (59179619407473602822064953708471000000000000000000100000000000000001*10^5) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_315 : part (59179619407965309917039699726791*10^41) (5917961945664824820148821*10^48) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_322 : part (5912983839569958248661463*10^49) (591298886186772700877483523677501*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_329 : part (591796194074736023012559746936363*10^41) (59179619407473602301753282426583300000000000000000001*10^21) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_336 : part (59179619407473607228625138156977*10^42) (591796194074785292726049258199174*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_343 : part (9349338904947706309340761351401*10^43) (5419668045712102514506016804*10^47) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_350 : part (5917961940249062112133302301433554*10^41) (5917961940742382988401010317*10^47) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_357 : part (5917961940747365917068565751368639000000000000000000000000000000000001*10^5) (5917961940747365917068565751368684000001*10^35) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_364 : part (5917961999817084429459*10^53) (5917966867619216664424553284448*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_371 : part (5916311388651*10^63) (5917463647832909896233034367193496*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_378 : part (591796194074783411857125858264724*10^43) (591796194074783461633253604288252*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_385 : part (59179619407478346163872833947345479*10^41) (591796194074783466555208582036714*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_392 : part (596614166915431358381372681125330490000000001*10^31) (9349338904942708670913056835065*10^45) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_399 : part (591791112041421154376464356421747*10^44) (5917955344084843542*10^58) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_406 : part (591796194079470454869167413494982363*10^41) (591796194079470454875713303024660838*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_413 : part (591796194079470459742905792552484*10^44) (591796194079470946572958103354285*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_420 : part (596614166910270476017851014090216724*10^41) (934933890499491900770015470852558344*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_427 : part (59179111251012563420942*10^55) (591791161789*10^66) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_434 : part (59179619454817917553446592553*10^49) (5917961945481796733349845954*10^50) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_441 : part (5917961945481796738372704399900819686*10^41) (591796194548179673837270921797127294*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_448 : part (59179668624536427987378613753237026670000001*10^34) (59661416649318274711205691*10^52) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_455 : part (591298888725916*10^64) (59174631213286475645648890690193*10^47) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_462 : part (59179614241805474106801583929328373305*10^41) (59179614241805475706642767693229713743*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_469 : part (5917961424180547575647205397325948111501*10^39) (591796142418054757564720539781266237*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_476 : part (591796142959911619489973460327*10^49) (591796147335075309236209669430940959*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_483 : part (983113562390713065*10^61) (54196112755175390284436908182935866310300000000000000000000000000000001*10^9) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_490 : part (591791924844352635375241*10^56) (591791924849274632437113759227452*10^47) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_497 : part (591791929827333632404680455011216906918*10^41) (591791929827333632404680455011266736761*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_504 : part (591791929827333632453855518*10^53) (5917919298273336373216054310682107397220000000000000000000001*10^19) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_511 : part (591791978007573491927250993577729835537*10^41) (591796846841419011857450162570435679537*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a2_0 : part 0 (10^80) 80 (tree root2) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_3 : part (258519671960324198666341749594559*10^47) (25851967874104881682925349058029768*10^45) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_10 : part (258519678741726956087599758017725501825*10^41) (2585196787417269872701406900854882633*10^43) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_17 : part (5652835218762771710106712948023512*10^46) (10^80) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a9_0 : part 0 (10^80) 80 (tree root9) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_4 : part (5512392717422496291513468596041031*10^46) (5512392762044915*10^64) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_11 : part (55177315646409231181787651175968374*10^45) (5517731564694311140336525*10^55) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_18 : part (551773156469431168411673879464284466116000000000001000001*10^23) (551773156469431168411673879464284912336*10^41) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_25 : part (551773156469486136169866437108175*10^47) (5517731564699818359935004568410173497*10^43) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_32 : part (5562353040887291216483763165282088971*10^43) (55623585915*10^69) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a15_3 : part (637125761087835221173186310739723751*10^43) (10^80) 80 (tree root15) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a22_0 : part 0 (10^80) 80 (tree root22) 0 = true := by decide +kernel
end LowFour

namespace LowFive
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_4 : part (20001001*10^6) 200000000000002 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_11 : part (100100000001*10^7) 10000000000000010020 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_18 : part 1000000010100000000100 1001000000000010000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_25 : part (1000000010000000002*10^5) (100010000000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_32 : part 5000000000010100000101000 (50000000001003*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_39 : part (500000100001000101*10^7) 5000002000000000000010100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_46 : part (50010000000001001*10^8) (50010001*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_53 : part (51000000000100001001*10^5) 5100001000000000000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_60 : part (540100000000000000101*10^5) (59000000000000000002*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_67 : part 591000000000000000000002001 (591000000000101*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_74 : part (59600100000101*10^13) (59611000001*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_81 : part 5912100000000000000000000011 (59170000000000001000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_88 : part (541910000000001000000001*10^5) (5901900000001*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_95 : part (5917900000000001001001*10^7) 59179000001000000000001000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_102 : part (590146*10^24) 591298001000000000000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_109 : part (591796000000000001001001*10^6) (59179600000010001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_116 : part (54196680000000001*10^14) 5912983000000000000100000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_123 : part 5917961001000000010000000000100 (5917961101*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_130 : part (9349333001000000001*10^12) (43613278*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_137 : part 59179614000000000000000002010000 (5917961400000000100000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_144 : part (591796190011*10^20) 59179663000000000000000001000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_151 : part (585190574*10^24) (591298881000001*10^18) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_158 : part (59179619400000001000100001*10^7) 591796194000100000000000000011000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_165 : part 591796681000000100000000000010000 596614161000000000000000000000011 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_172 : part (5912983331*10^24) (591298881700001*10^19) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_179 : part (59179619400000000100000010001*10^5) 5917961940000020000000000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_186 : part (591796199400000010000000001*10^7) 5917966862000000000000100000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_193 : part (5419668045200000001001*10^13) 54688387542000000000000000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_200 : part (591796144240000000001*10^14) (591796188460000001*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_207 : part (591796194070000001100001*10^11) (59179619407001*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_214 : part 59661416696010000000000000000000001 93493384066000000000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_221 : part (5912988812640000000000001000001*10^5) (591631133882*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_228 : part (59179619402900000000000001*10^10) 591796194074000000000000100000100100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_235 : part 591796194079000100000000000000100001 591796194079010010000000000000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_242 : part 596614658617000000000000000000000001 (9349338848*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_249 : part (5912938096239*10^24) (59129888126920011*10^20) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_256 : part 5917961442449000001000000000000000100 5917961940244000000000001000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_263 : part (59179619407470000000000101*10^11) (5917961940747000001000000000002*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_270 : part (5917966862685*10^24) 5917966867619010000000000000000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_277 : part (54146352863813*10^24) (54196680407395*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_284 : part (59174636478324000000000000001*10^9) (59174636478865*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_291 : part (5917961940731800000000000001*10^10) (59179619407467*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_298 : part (59179619407478000001000000000001*10^6) (59179619407478001000000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_305 : part (591796686761920000100000000001*10^8) (59655800086*10^27) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_312 : part (436630095951264*10^24) (541961875*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_319 : part (591631182*10^30) 591746364783243000000000000000000010100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_326 : part (591796149161427*10^24) (59179619402490110000000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_333 : part (59179619407473110001*10^19) 591796194074736000000000010000001000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_340 : part (5917961945664330100000000000000001*10^5) (5917961999314*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_347 : part (596619083986388*10^24) (934933735338527*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_354 : part (54196680457121071*10^23) (5468838754229*10^27) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_361 : part 5917463647832435000100000000000000010000 (59178068830405*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_368 : part (591796194024906200010000001*10^13) (5917961940731859*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_375 : part 5917961940747360100000000000000000010100 (591796194074736500000000000010001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_382 : part (5917961945614502*10^24) (5917961945664337001000000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_389 : part (59661416691548340000001*10^17) (5966146088813*10^27) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_396 : part (541916083290717671*10^23) (54196680452148981*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_403 : part (59129888126970182000001*10^18) (59173085807338259*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_410 : part (59179503610093551*10^24) (59179614424445500000000000000100001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_417 : part (59179619407473156*10^24) (591796194074736041000001*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_424 : part 59179619407473659000000010000000000010010 (591796194074736590000101*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_431 : part (59179619490962956*10^24) (59179619998170844000000001*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_438 : part (59661416691548837*10^24) 59666333663498043000000000000000000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_445 : part (5419160832907692390001*10^20) (5419668040739599450000000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_452 : part (591298881269758105*10^24) (591298881269758642000000000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_459 : part (59179111204663411910000000000001*10^10) (59179111795365*10^28) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_466 : part 591796194073133894000000000000000000010000 591796194074285168000000000000000000110000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_473 : part (591796194074783461000110000001*10^12) (5917961940747834611000000000100001*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_480 : part 591796194074788388000000000000000000010000 (591796194079601433000000100001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_487 : part (591796686263675123*10^24) (591796686761978431000000001*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_494 : part (934933392191968067*10^24) (934933890494773097000000000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_501 : part (5419668045714402033*10^24) 5419668045764232319000000100000000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_508 : part (591298881264540990400000000000000001*10^7) (5916311338*10^33) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_515 : part (59179111204142607*10^26) (5917911129*10^33) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_522 : part (5917961940296401738000000010000001*10^9) 5917961940744475954000000000000000000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_529 : part 5917961940794704543000000001000001000010000 (59179619407947045430000100000000010001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_536 : part (5917961940794704592000000000000001*10^9) 5917961940794709460000000000000000000010001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_543 : part (59179619456619451181*10^23) (5917961999863862483*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_550 : part (5966141664129675661*10^24) (596614166910270471600000000000000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_557 : part (934933895312480827*10^25) (9393525694352619441*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_564 : part (54196680493740460652*10^24) (54688387594847382772*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_571 : part (591631138349582726*10^26) (591746358651014*10^29) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_578 : part (59179111251061733149*10^24) (591791161789734193800000001*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_585 : part (59179619404096686833000000100000000001*10^6) (5917961940990415058*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_592 : part 59179619454817469572000000000000000000001000 (591796194548179175532*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_599 : part (591796194548179673830010001001*10^14) (59179619454817967387*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_606 : part 59179619454866147008000000000000001000000100 (59179619459236636916*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_613 : part (59179668624536422959*10^24) (5917966862453642798700001001*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_620 : part (59666333616280202349*10^24) (93493339266896043873*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_627 : part (535360241533307*10^30) (54191608559070508866*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_634 : part (590146570943367118063000001*10^18) (5912938565271758*10^29) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_641 : part (591746312132864208323*10^24) 591746312132864756456000000000000000000001001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_648 : part (5917911693894267597061*10^23) (59179165118666887*10^28) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_655 : part (5917961424180098442*10^26) (59179614241805425926100000000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_662 : part (5917961424180547575640000000000000001001*10^5) (59179614241805475756400000000101*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_669 : part 591796142418054757569010000000000000000010000 (591796142418059176238001*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_676 : part (5917961428447847487*10^26) 591796142900841994764000000001000000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_683 : part (59179619168775291*10^28) (591796191687768477047000000000000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_690 : part (596614114834532677289*10^24) (596614114884362953510000000000101*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_697 : part 934933848000226755651000000010000000000001000 (93493384800071845289800000000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_704 : part (5419611275019231521823*10^24) (5419611275517539023460000000000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_711 : part (59129361572405*10^32) (5912936213302461334063101*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_718 : part (5917411090771452481902000001*10^18) (5917411090771457309328*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_725 : part (59179142162973615934650000001*10^17) (59179147089892121*10^29) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_732 : part (591791929329035040009800000000000002*10^10) (591791929329035974932*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_739 : part (5917919298273331390727*10^24) 5917919298273336324041000000000000000011000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_746 : part 5917919298273336324046000010000000000000100001 (5917919298273336324046002000000000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_753 : part 5917919298273336816733010000000000000000000100 (5917919298273385095973000000000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_760 : part 5917919298760055746617000000000000000000000010 (591791929876503872263101*10^22) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_767 : part (5917968463431115193579000000000001*10^12) (5917968468414190118574000000000000100001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_774 : part (5966198434393202070707001*10^21) (5966198434880911443*10^27) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_781 : part 9349385614608945424829100000000000000000000100 (9349385619525461277956*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a1_3 : part (64169991605321264*10^29) (65296540603*10^35) 46 (tree root1) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_2 : part (134598638442525206*10^28) (134598682974406715786*10^25) 46 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a6_0 : part 0 (10^46) 46 (tree root6) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_5 : part (258512890568924680786*10^25) (2585128973493364033377*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_12 : part (2585196780636853048976*10^24) (258519678063997639791*10^25) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_19 : part 2585196787417269560841000001010000000000000100 (258519678741726956084100100011*10^16) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_26 : part (2585196787417574642*10^27) (2585196787448455542456*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_33 : part (2585409647701710878351*10^24) 2585430933782916510942000000000000000000000010 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_40 : part (2897527067069036829371000000000001*10^12) (289783996833039*10^31) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a10_0 : part 0 (10^46) 46 (tree root10) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_1 : part (41916524*10^38) (931580782445800917452700000000000001*10^10) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_8 : part (93628799205452133051190001000000000000001*10^5) (93628799205452133051661*10^23) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a17_0 : part 0 (10^46) 46 (tree root17) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a20_0 : part 0 (10^46) 46 (tree root20) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_6 : part (17846759039309763*10^28) (624682530504369181231*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_13 : part (5072951516096626947901*10^24) (5077413218480659872858*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_20 : part (55172089204909*10^32) (5517296145055484864249*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_27 : part (5517731020810641765813*10^24) (5517731020865619858985*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_34 : part (55177315641505368157360101*10^20) (5517731564606651155361*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_41 : part 5517731564694311684111000000000010000000000100 (551773156469431168411100000011*10^16) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_48 : part (5517731564694311684116100000000001*10^12) (551773156469431168416600000000000001*10^10) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_55 : part (551773156469436610763900002*10^19) (5517731564694861361649*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_62 : part (5517731569156563980414000000001*10^15) (5517731569156563985965*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_69 : part (5517742805111136867408*10^24) (5517786032730949757872*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_76 : part (55623095578677678*10^29) (55623530408872912110400000000000001*10^11) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_83 : part (6696*10^42) (10^46) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_1 : part (117851832*10^36) (63291207187911891*10^28) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_8 : part (63712007945948349*10^28) (637120544409572054552*10^24) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a28_0 : part 0 (10^46) 46 (tree root28) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a35_0 : part 0 (10^46) 46 (tree root35) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a40_2 : part (4325464952618647536875*10^24) (4325464988370146007923*10^24) 46 (tree root40) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a45_0 : part 0 (10^46) 46 (tree root45) 0 = true := by decide +kernel
end LowFive
